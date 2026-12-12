import JsDispatchText
import SharedScanner

/- Untrusted binary preflight. SharedScannerBytes rechecks the rendering
against include_str by kernel reduction. Never execute an unrecognized file. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args
    | throw (IO.userError "usage: ValidateSharedScannerMain.lean MODULE.mjs")
  let some expected := JsDispatch.Text.render SharedScanner.program
    | throw (IO.userError "invalid dispatch reference")
  let bytes ← IO.FS.readBinFile path
  unless bytes == (String.ofList expected).toUTF8 do
    IO.eprintln "Shared scanner bytes differ from the canonical dispatch text."
    return 1
  IO.println "Shared scanner preflight matched. Kernel checking is required."
  return 0
