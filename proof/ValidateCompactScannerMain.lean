import CompactScannerText

/- Fast rejection on raw bytes, including malformed UTF-8. Successful
preflight still requires CompactScannerBytes and CompactScannerArtifact. -/
def main (args : List String) : IO UInt32 := do
  let route :: paths := args
    | throw (IO.userError "usage: ValidateCompactScannerMain.lean llbc|aeneas MODULE.mjs ...")
  let r ← match route with
    | "llbc" => pure CompactScanner.Route.llbc
    | "aeneas" => pure CompactScanner.Route.aeneas
    | _ => throw (IO.userError "unknown frontend")
  if paths.isEmpty then throw (IO.userError "missing module")
  let expected := (CompactScanner.Text.render r).toUTF8
  let mut status := 0
  for path in paths do
    let bytes ← IO.FS.readBinFile path
    if bytes == expected then
      IO.println s!"{route} matched {path}"
    else
      IO.eprintln s!"{route} byte mismatch {path}"
      status := 1
  return status
