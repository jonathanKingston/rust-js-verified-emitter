//! Publish complete checked artifacts for the opt-in compiler commands.
use std::{
    fs::{self, File},
    io::Write,
    path::PathBuf,
};

// Never truncate a caller's file. Roll back our own files on ordinary I/O
// errors. This is not crash-atomic publication across directories.
pub fn write_new(files: &[(PathBuf, String)]) -> Result<(), String> {
    let mut created = vec![];
    for (path, contents) in files {
        let written = File::create_new(path).and_then(|mut file| {
            created.push(path);
            file.write_all(contents.as_bytes())
        });
        if let Err(err) = written {
            let mut error = format!("{}: {err}", path.display());
            for file in created {
                if let Err(err) = fs::remove_file(file) {
                    error.push_str(&format!("; cleanup {}: {err}", file.display()));
                }
            }
            return Err(error);
        }
    }
    Ok(())
}
