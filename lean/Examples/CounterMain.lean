import Examples.Counter
import LeanUI.Live
/-- `example-counter`: render the counter example's initial and scripted states to PNGs,
or with `--live` run it in a window. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Live.runExample Examples.Counter.app Examples.Counter.demo args
