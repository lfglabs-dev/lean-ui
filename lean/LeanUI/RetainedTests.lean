import LeanUI.VulkanPipeline

namespace LeanUI.RetainedTests
open LeanUI.Vk

private def fresh : IO VkOffscreenReadback := do
  match ← createOffscreenReadback with
  | .error msg => throw (IO.userError msg)
  | .ok ctx => pure ctx

def run : IO Unit := do
  for scale in [120,192] do
    let px (n : Nat) := n * scale / 120
    let w := px 200
    let h := px 120
    let r : Rect := ⟨px 20, px 15, px 30, px 35⟩
    let q (c : Color) : Prim := .quad r c 4 0 0
    let a := q 0xFFA030FF
    let b := q 0x3060FF80
    let shadow := Prim.shadow ⟨px 125, px 60, px 30, px 25⟩ 0x00000080 6 10
    let close := Prim.shadow r 0x00000080 5 8
    let clip := Prim.clipPushRounded r (4,4,4,4)
    let mask := Prim.mask 0 ⟨0,0,8,8⟩ r 0xFFFFFFFF
    let im := Prim.image 0 ⟨0,0,0,0⟩ r 0 1
    let cases : Array Scene := #[#[shadow,a,b], #[shadow,b,a], #[shadow,a], #[shadow,b],
      #[shadow], #[shadow,close], #[shadow,a,close], #[shadow,b,close], #[shadow,clip,a,.clipPop],
      #[shadow,clip,b,.clipPop], #[a,.backdropBlur 3], #[b,.backdropBlur 3], #[.layerPush 128,b,.layerPop],
      #[mask], #[mask,b], #[mask,a], #[im], #[im,b], #[a,b], #[b], #[]]
    let full ← IO.mkRef (← fresh)
    let test ← try IO.mkRef (← fresh) catch e =>
      destroyOffscreenReadback (← full.get)
      throw e
    try
      for i in [:cases.size] do
        let scene := cases[i]?.getD #[]
        let bits := ByteArray.mk (Array.replicate 256 (if i < 14 then 255 else 64))
        let atlas : Text.GlyphAtlasCache := { pages := #[{atlas := {width := 8,height := 8}, rgba := bits}]
                                              generation := if i < 15 then 1 else 2
                                              gpuDirtyRects := if i == 14 then #[(0, ⟨0,0,8,8⟩)] else #[] }
        let imgs : ImageStore := if i == 16 || i == 17 then
          #[{width := 8, height := 8, generation := i, rgba := ByteArray.mk (Array.replicate 256 (if i == 16 then 23 else 255))}] else #[]
        let clear := if i < 19 then 0x556677FF else 0
        let (next, res) ← renderOffscreenInstanced (← full.get) w h clear atlas scene false imgs
        full.set next
        let .ok expected := res | throw (IO.userError "reference failed")
        let (nextT, out) ← renderOffscreenInstanced (← test.get) w h clear atlas scene false imgs true
        test.set nextT
        let .ok actual := out | throw (IO.userError "retained failed")
        unless actual == expected && actual.size == w*h*4 do
          let n := min actual.size expected.size
          let diffs := (List.range n).filter fun j => actual.get! j != expected.get! j
          let maxD := diffs.foldl (fun m j => max m (Int.natAbs ((actual.get! j).toNat - (expected.get! j).toNat : Int))) 0
          let px := (diffs.map (· / 4)).eraseDups.take 8
          throw (IO.userError s!"mismatch {scale} {i}: {diffs.length} bytes differ (max {maxD}), pixels {px.map fun p => (p % w, p / w)} of {w}x{h}")
      -- A changing quad outside a layer-scoped blur, an opacity badge and an unchanged image must
      -- match a full render, as must a base-target blur (full viewport) and image removal (`#[]`).
      let side : Rect := ⟨0, 0, px 40, h⟩
      let badge : Rect := ⟨px 8, px 8, px 16, px 16⟩
      let far : Rect := ⟨px 140, px 70, px 24, px 18⟩
      let bgFar : Prim := Prim.quad ⟨px 136, px 66, px 32, px 26⟩ 0x336699FF 0 0 0
      let haloQuad : Rect := ⟨px 36, px 40, px 12, px 12⟩
      let layerBlur : Scene :=
        #[Prim.clipPush side, Prim.layerPush 220, Prim.quad side 0x203040FF 0 0 0, Prim.backdropBlur 3, Prim.layerPop, Prim.clipPop]
      let layer : Scene := #[Prim.layerPush 180, Prim.quad badge 0xFF8040FF 2 0 0, Prim.layerPop]
      let picture := Prim.image 0 ⟨0, 0, 0, 0⟩ ⟨px 150, px 8, px 20, px 20⟩ 0
      let stable : ImageStore :=
        #[{width := 8, height := 8, generation := 1, rgba := ByteArray.mk (Array.replicate 256 40)}]
      let outside := #[bgFar] ++ layerBlur ++ layer ++ #[picture, Prim.quad far 0x10C040FF 0 0 0]
      let outside' := #[bgFar] ++ layerBlur ++ layer ++ #[picture, Prim.quad far 0xE04010FF 0 0 0]
      let inside := layerBlur ++ #[Prim.quad haloQuad 0x101010FF 0 0 0]
      let inside' := layerBlur ++ #[Prim.quad haloQuad 0xF0F0F0FF 0 0 0]
      let baseBlur := #[bgFar, Prim.clipPush side, Prim.backdropBlur 3, Prim.clipPop, Prim.quad far 0x10C040FF 0 0 0]
      let baseBlur' := #[bgFar, Prim.clipPush side, Prim.backdropBlur 3, Prim.clipPop, Prim.quad far 0xE04010FF 0 0 0]
      let imgScene1 := #[picture, Prim.quad far 0x10C040FF 0 0 0]
      let imgScene2 := #[picture, Prim.quad far 0xE04010FF 0 0 0]
      let pairs : Array (Scene × ImageStore × Scene × ImageStore) :=
        #[(outside, stable, outside', stable),
          (inside, stable, inside', stable),
          (baseBlur, stable, baseBlur', stable),
          (imgScene1, stable, imgScene2, #[])]
      for pair in [:pairs.size] do
        let (first, imgs1, second, imgs2) := pairs[pair]!
        let (full1, ref1) ← renderOffscreenInstanced (← full.get) w h 0x112233FF {} first false imgs1
        full.set full1
        let .ok _ := ref1 | throw (IO.userError "scoped reference setup failed")
        let (full2, ref2) ← renderOffscreenInstanced (← full.get) w h 0x112233FF {} second false imgs2 false
        full.set full2
        let .ok expected := ref2 | throw (IO.userError "scoped reference failed")
        let (test1, _) ← renderOffscreenInstanced (← test.get) w h 0x112233FF {} first false imgs1
        test.set test1
        let (test2, out) ← renderOffscreenInstanced (← test.get) w h 0x112233FF {} second false imgs2 true
        test.set test2
        let .ok actual := out | throw (IO.userError "scoped retained failed")
        unless actual == expected do throw (IO.userError s!"scoped mismatch {scale} {pair}")
      -- Reject a short resized upload without consuming the caller's context.
      let .error _ ← renderOffscreenPresent (← test.get) (w+8) (h+8) ByteArray.empty
        | throw (IO.userError "short CPU upload was accepted")
      -- Switching to CPU pixels invalidates the previously retained scene.
      let noise := ByteArray.mk (Array.replicate (w*h*4) 127)
      let .ok (overwritten, _) ← renderOffscreenPresent (← test.get) w h noise
        | throw (IO.userError "external write failed")
      test.set overwritten
      unless overwritten.pipe.previous.isNone do throw (IO.userError "stale retained scene")
      for (rw, rh) in [(w,h), (w+8,h+8), (w,h)] do
        let (refNext, refPixels) ← renderOffscreenInstanced (← full.get) rw rh 0 { generation := 2 } #[a]
        full.set refNext
        let (testNext, testPixels) ← renderOffscreenInstanced (← test.get) rw rh 0 { generation := 2 } #[a] (reuse := true)
        test.set testNext
        let .ok expected := refPixels | throw (IO.userError "resize reference failed")
        let .ok actual := testPixels | throw (IO.userError "resize candidate failed")
        unless actual == expected do throw (IO.userError s!"target mismatch {rw} {rh}")
    finally
      destroyOffscreenReadback (← test.get)
      destroyOffscreenReadback (← full.get)
    IO.println s!"scale120={scale} work_units={cases.size + 5} error_count=0"

end LeanUI.RetainedTests
