import Examples.Todo
import LeanUI.Live
/-- `example-todo`: render the todo example's initial and scripted states to PNGs,
or with `--live` run it in a window. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Live.runExample Examples.Todo.app Examples.Todo.demo args
