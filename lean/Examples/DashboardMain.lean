import Examples.Dashboard
import LeanUI.Live
/-- `example-dashboard`: render the dashboard example's initial and scripted states to PNGs,
or with `--live` run it in a window. -/
def main (args : List String) : IO UInt32 :=
  LeanUI.Live.runExample Examples.Dashboard.app Examples.Dashboard.demo args
