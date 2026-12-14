// Compiler capability probe only. Never shipped to the browser.
use pulldown_cmark::{Parser, html};

#[cfg(not(feature = "str"))]
pub fn render(bytes: &[u8]) -> String {
    from_text(str::from_utf8(bytes).expect("UTF-8 Markdown"))
}

#[cfg(feature = "str")]
pub fn render(text: &str) -> String {
    from_text(text)
}

fn from_text(markdown: &str) -> String {
    let mut output = String::new();
    html::push_html(&mut output, Parser::new(markdown));
    output
}
