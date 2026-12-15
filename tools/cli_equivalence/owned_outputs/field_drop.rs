// Negative input. A user destructor is observable even on a one-field record.
include!("../../llbc_owned_text_fixture.rs");

impl Drop for SavedTitle {
    fn drop(&mut self) {
        self.title.clear();
    }
}
