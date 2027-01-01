"""Check that shortened documentation pages stay the same documents."""

from __future__ import annotations

import re
import shutil
import subprocess
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import urljoin

import pytest

from lean_pool import documentation_pages
from lean_pool.documentation_pages import PageError, compact_page, compact_pages

SITE = "https://leanpool.github.io/lean-pool/"
PAGE = "LeanPool/Demo/Section/Part.html"
ROOT = "../../.././"
MATHLIB = "https://leanprover-community.github.io/mathlib4_docs/find/?pattern="
# Shaped like doc-gen's own output, including the end tags it writes for elements
# that have none and the doubled slash its search data is fetched with.
DOCUMENT = f"""<html lang="en"><head><meta charset="UTF-8"></meta>\
<link rel="stylesheet" href="{ROOT}style.css"></link>\
<link rel="prefetch" href="{ROOT}/declarations/declaration-data.bmp" as="image"></link>\
<title>LeanPool.Demo.Section.Part</title>\
<script defer="true" src="{ROOT}mathjax-config.js"></script>\
<script>const SITE_ROOT="{ROOT}";</script>\
<script type="module" src="{ROOT}search.js"></script></head>\
<body><input id="nav_toggle" type="checkbox"></input><form id="search_form">\
<input type="text" name="q" autocomplete="off"></input>&#32;\
<button id="search_button" onclick="javascript: form.action='{ROOT}search.html';">\
Search</button></form><nav class="internal_nav"><a href="#top">return to top</a>\
<ul id="imported-by-LeanPool.Demo.Section.Part" class="imported-by-list"></ul></nav>
<main>
<div class="decl" id="Demo.f'"><div class="theorem"><div class="gh_link">\
<a href="https://github.com/LeanPool/lean-pool/blob/0a/LeanPool/Demo.lean#L1-L2">source\
</a></div><div class="decl_header"><span class="decl_kind">theorem</span>
<span class="decl_name"><a class="break_within" \
href="{ROOT}LeanPool/Demo/Section/Part.html#Demo.f'"><span class="name">f'</span></a>\
</span><div class="decl_type"><span class="fn">\
<a href="{MATHLIB}Set#doc">Set</a> \
<a href="{ROOT}LeanPool/Demo/Other.html#Demo.«a &lt; b»">a &lt; b</a> &amp; \
<a href="{ROOT}foundational_types.html">Type</a></span></div></div>\
<p>See \
<a href="{ROOT}LeanPool/Demo/Section/Part.html#Demo.g" title="A &quot;g&quot;">g</a><br>
<span style='color:red;'>Error</span> <img src="a b.png" alt=""></p></div></div></main>
<nav class="nav"><iframe src="{ROOT}navbar.html" class="navframe" frameBorder="0">\
</iframe></nav></body></html>"""


# The same page as doc-gen writes it since Lean 4.37, through Lean's HTML printer:
# an element without an end tag is closed in its start tag.
SELF_CLOSED = re.sub(r"<(meta|link|input)\b([^<>]*)></\1>", r"<\1\2/>", DOCUMENT)
# That printer escapes only `&` and `"` in a value, so names keep their brackets.
BRACKETS = re.sub(
    r'="[^"]*"', lambda value: value[0].replace("&lt;", "<"), SELF_CLOSED
).replace('id="Demo.f\'"', 'id="Demo.«term_<_»"')
# `Lean.Html.isVoidElement`: the elements that printer closes this way.
VOID = "area base br col embed hr img input link meta param source track wbr".split()


class Document(HTMLParser):
    """Record what a page parses to, with addresses resolved against its own."""

    def __init__(self, page: str, content: bytes) -> None:
        """Parse a page published at the given path."""
        super().__init__()
        self.address = SITE + page
        self.parts: list[tuple] = []
        self.feed(content.decode())
        self.close()

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        """Record an element with its attributes in order."""
        self.parts.append(
            (
                tag,
                [
                    (name, urljoin(self.address, value))
                    if name in {"href", "src"}
                    else (name, value)
                    for name, value in attrs
                ],
            )
        )

    def handle_startendtag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        """Record a start tag that ends in a slash as a browser reads it in HTML."""
        self.handle_starttag(tag, attrs)

    def handle_endtag(self, tag: str) -> None:
        """Record an end tag, except those a browser ignores."""
        if tag not in {"meta", "link", "input"}:
            self.parts.append(("/" + tag,))

    def handle_data(self, data: str) -> None:
        """Record text, whitespace included."""
        self.parts.append(("text", data))


def shorten(attribute: str) -> str:
    """Return how one attribute of a link on ``PAGE`` is spelled afterwards."""
    page = f"<html><a {attribute}>x</a></html>".encode()
    return compact_page(PAGE, page).decode()[len("<html><a ") : -len(">x</a></html>")]


def test_short_page_is_the_same_document() -> None:
    """Elements, attributes, text and resolved addresses all survive."""
    before = DOCUMENT.encode()
    after = compact_page(PAGE, before)
    assert len(after) < 0.9 * len(before)
    expected = Document(PAGE, before).parts
    # The search data moves, and the page's script asks for it by itself.
    links = [part for part in expected if part[0] == "link"]
    (prefetch,) = [link for link in links if ("rel", "prefetch") in link[1]]
    expected.remove(prefetch)
    assert Document(PAGE, after).parts == expected
    # Scripts build addresses from this constant, and the text is not markup.
    assert f'const SITE_ROOT="{ROOT}";'.encode() in after


def test_short_page_is_not_changed_again() -> None:
    """A second pass finds nothing to do."""
    once = compact_page(PAGE, DOCUMENT.encode())
    assert compact_page(PAGE, once) == once


def test_self_closed_page_shortens_to_the_same_bytes() -> None:
    """Lean 4.37's spelling of an element without an end tag publishes the same."""
    assert SELF_CLOSED.count("/>") == DOCUMENT.count("></meta>") + DOCUMENT.count(
        "></link>"
    ) + DOCUMENT.count("></input>")
    assert SELF_CLOSED.count("/>") == 5
    assert compact_page(PAGE, SELF_CLOSED.encode()) == compact_page(
        PAGE, DOCUMENT.encode()
    )


def test_brackets_in_quoted_values_are_kept() -> None:
    """A page with notation such as `a < b` has `<` in its ids and addresses."""
    content = BRACKETS.encode()
    assert content.count(b"<") > len(documentation_pages.TAG.findall(content))
    short = compact_page(PAGE, content)
    assert b'id="Demo.\xc2\xabterm_<_\xc2\xbb"' in short
    assert b'href="../Other.html#Demo.\xc2\xaba < b\xc2\xbb"' in short
    expected = Document(PAGE, content).parts
    links = [part for part in expected if part[0] == "link"]
    (prefetch,) = [link for link in links if ("rel", "prefetch") in link[1]]
    expected.remove(prefetch)
    assert Document(PAGE, short).parts == expected
    assert compact_page(PAGE, short) == short


def test_tag_shaped_brackets_in_quoted_values_are_kept() -> None:
    """A declaration ID can spell a tag without opening that element."""
    content = '<html><title>Demo</title><a id="Demo.«<title>»">text</a></html>'.encode()
    short = compact_page(PAGE, content)
    assert Document(PAGE, short).parts == Document(PAGE, content).parts
    assert compact_page(PAGE, short) == short


def test_raw_text_check_starts_after_the_whole_tag() -> None:
    """The text starts after the attributes, even when they contain brackets."""
    content = b'<html><title data-shape="><">Demo</title></html>'
    short = compact_page(PAGE, content)
    assert Document(PAGE, short).parts == Document(PAGE, content).parts


@pytest.mark.parametrize("name", [*VOID, "BR", "Meta"])
def test_slash_goes_from_every_element_without_an_end_tag(name: str) -> None:
    """HTML ignores the slash on these elements, whatever precedes it."""
    for tag, short in (
        (f"<{name}/>", f"<{name}>"),
        (f'<{name} id="a"/>', f"<{name} id=a>"),
        (f'<{name} id="a" hidden/>', f"<{name} id=a hidden>"),
        (f'<{name} data-path="a/"/>', f'<{name} data-path="a/">'),
        (f"<{name} id=a />", f"<{name} id=a>"),
    ):
        page = f"<html><p>{tag}</p></html>"
        after = compact_page(PAGE, page.encode()).decode()
        assert after == f"<html><p>{short}</p></html>"
        parsed = Document(PAGE, page.encode()).parts
        assert Document(PAGE, after.encode()).parts == parsed


def test_slash_without_a_space_belongs_to_an_unquoted_value() -> None:
    """`<a href=x/>` is an open element whose address ends in a slash."""
    page = b"<html><link href=a/>text</html>"
    assert compact_page(PAGE, page) == b'<html><link href="a/">text</html>'


@pytest.mark.parametrize("foreign", ["svg", "SVG", "math"])
def test_slash_stays_on_a_page_with_foreign_content(foreign: str) -> None:
    """Inside SVG and MathML the slash closes the element, so no slash is touched."""
    page = (
        f'<html><head><meta charset="UTF-8"/></head><body><{foreign} width="1">'
        f'<link href="{ROOT}a.css"/></{foreign}><br/></body></html>'
    )
    after = compact_page(PAGE, page.encode())
    assert (
        after
        == (
            f"<html><head><meta charset=UTF-8 /></head><body><{foreign} width=1>"
            f"<link href=../../../a.css /></{foreign}><br /></body></html>"
        ).encode()
    )
    assert compact_page(PAGE, after) == after


@pytest.mark.parametrize(
    ("address", "expected"),
    [
        (f"{ROOT}LeanPool/Demo/Section/Part.html#Demo.f", "#Demo.f"),
        (f"{ROOT}LeanPool/Demo/Section/Part.html", "Part.html"),
        # The query makes this another address.
        (f"{ROOT}LeanPool/Demo/Section/Part.html?jump=src#f", "Part.html?jump=src#f"),
        (f"{ROOT}LeanPool/Demo/Section/Else.html#g", "Else.html#g"),
        (f"{ROOT}LeanPool/Demo/Section.html", "../Section.html"),
        (f"{ROOT}LeanPool/Demo/Section/Part/A.html", "Part/A.html"),
        (f"{ROOT}LeanPool/Other/B.html#h", "../../Other/B.html#h"),
        (f"{ROOT}find/?pattern=x#doc", "../../../find/?pattern=x#doc"),
        (f"{ROOT}/declarations/d.bmp", "../../..//declarations/d.bmp"),
        (f"{ROOT}LeanPool/Demo/Section/a:b.html", "./a:b.html"),
        (f"{ROOT}LeanPool/Demo/Section//b.html", ".//b.html"),
        (f"{ROOT}LeanPool/Demo/./Section/../C.html", "../C.html"),
        (f"{ROOT}LeanPool/Demo/Section/Part.html#", "#"),
        ("#Demo.f", "#Demo.f"),
        ("LeanPool/Demo.html", "LeanPool/Demo.html"),
        # These leave the site, or could mean another path than they seem to.
        ("../../../../elsewhere", "../../../../elsewhere"),
        ("../../..", "../../.."),
        (f"{ROOT}%2e%2e/a.html", f"{ROOT}%2e%2e/a.html"),
        (f"{ROOT}a\\..\\b.html", f"{ROOT}a\\..\\b.html"),
        ("https://example.org/a.html#b", "//example.org/a.html#b"),
        ("http://example.org/a", "http://example.org/a"),
        ("mailto:a@example.org", "mailto:a@example.org"),
    ],
)
def test_addresses_are_shortened_to_the_same_place(address: str, expected: str) -> None:
    """Every short address resolves to what the long one did."""
    short = shorten(f'href="{address}"').removeprefix("href=").strip('"')
    assert short == expected
    assert urljoin(SITE + PAGE, short) == urljoin(SITE + PAGE, address)


@pytest.mark.skipif(shutil.which("node") is None, reason="needs Node's URL parser")
@pytest.mark.parametrize(
    ("address", "expected"), [("./foo//../bar", "foo/bar"), ("./a//b", "a//b")]
)
def test_empty_path_segments_count_as_in_a_browser(address: str, expected: str) -> None:
    """`..` removes an empty segment. `urljoin` ignores those, so Node resolves here."""
    short = shorten(f'href="{address}"').removeprefix("href=").strip('"')
    assert short == expected
    script = "const [page, ...links] = process.argv.slice(1);"
    script += "for (const link of links) console.log(new URL(link, page).href);"
    result = subprocess.run(
        ["node", "-e", script, SITE + PAGE, address, short],
        capture_output=True,
        text=True,
        check=True,
    )
    assert result.stdout.splitlines() == [f"{SITE}LeanPool/Demo/Section/{expected}"] * 2


@pytest.mark.parametrize(
    ("attribute", "expected"),
    [
        ('class="fn"', "class=fn"),
        ('class="break_within fn"', 'class="break_within fn"'),
        ('id="Demo.f\'"', 'id="Demo.f\'"'),
        ('id="a=b"', 'id="a=b"'),
        ('id="a`b"', 'id="a`b"'),
        ('id="«a&lt;b»"', "id=«a&lt;b»"),
        ('title=""', 'title=""'),
        # Without quotes some parsers would read an empty element here.
        ('data-path="a/"', 'data-path="a/"'),
        ("title='say \"x\"'", "title='say \"x\"'"),
        ("hidden", "hidden"),
        # Only addresses are resolved.
        ('data-path="./LeanPool/Demo.html"', "data-path=./LeanPool/Demo.html"),
        ('id="a" class="b"', "id=a class=b"),
    ],
)
def test_quotes_go_only_where_html_allows(attribute: str, expected: str) -> None:
    """An unquoted value holds no space, quote, equals sign, bracket or backtick."""
    assert shorten(attribute) == expected


@pytest.mark.parametrize(
    ("content", "message"),
    [
        ("<html><!-- note --></html>", r"unknown markup at byte 6: '<!-- note"),
        ("<html>a < b</html>", "unknown markup at byte 8"),
        # A slash closes no element that can have content: this one would stay open.
        ("<html><span/></html>", "unknown markup at byte 6"),
        ('<html><div class="a"/></html>', "unknown markup at byte 6"),
        ("<html><metadata/></html>", "unknown markup at byte 6"),
        ('<html><svg><path d="M0 0"/></svg></html>', "unknown markup at byte 11"),
        ("<html><br/ ></html>", "unknown markup at byte 6"),
        ("<html><a href=x<y>z</a></html>", "unknown markup at byte 6"),
        # A bracket in a quoted value is read; one in the text beside it is not.
        ('<html><a href="x<y">z</a> < </html>', "unknown markup at byte 26"),
        ('<html> < <a href="x<y">z</a></html>', "unknown markup at byte 7"),
        ('<html><a href="x<y">z</a></html><', "unknown markup at byte 32"),
        ('<html><a title="x<y" <b>z</b></a></html>', "unknown markup at byte 6"),
        ('<html><p class="open></p></html>', "unknown markup at byte 6"),
        ('<html><script>f("<b>")</script></html>', "unknown text in <script>"),
        ("<html><body><p>cut", "not a complete page"),
        ("", "not a complete page"),
    ],
)
def test_unreadable_page_is_refused(content: str, message: str) -> None:
    """A page that is not understood in full must stop the publication."""
    with pytest.raises(PageError, match=message) as error:
        compact_page(PAGE, content.encode())
    assert PAGE in str(error.value)


def test_module_pages_are_rewritten_in_place(tmp_path: Path) -> None:
    """Pages outside `LeanPool/` keep doc-gen's spelling: `404.html` has no address."""
    pages = ["404.html", PAGE, "LeanPool/Demo.html"]
    for page in pages:
        (tmp_path / page).parent.mkdir(parents=True, exist_ok=True)
        (tmp_path / page).write_text(DOCUMENT)
    size = len(DOCUMENT.encode())
    short = [compact_page(page, DOCUMENT.encode()) for page in pages[1:]]
    sizes = (2 * size, sum(map(len, short)))
    assert compact_pages(tmp_path, workers=2) == sizes
    assert [(tmp_path / page).read_bytes() for page in pages[1:]] == short
    assert (tmp_path / "404.html").read_text() == DOCUMENT
    assert compact_pages(tmp_path, workers=1) == (sizes[1], sizes[1])


def test_unreadable_page_stops_the_whole_site(tmp_path: Path) -> None:
    """The error crosses the worker process and names the page."""
    (tmp_path / "LeanPool").mkdir()
    (tmp_path / "LeanPool/A.html").write_text(DOCUMENT)
    (tmp_path / "LeanPool/B.html").write_text("<html><!doctype html></html>")
    with pytest.raises(PageError, match="LeanPool/B.html: unknown markup"):
        compact_pages(tmp_path, workers=1)
    assert (tmp_path / "LeanPool/B.html").read_text() == "<html><!doctype html></html>"


def test_tags_hold_further_brackets_only_in_quoted_values() -> None:
    """Passing over the brackets inside a tag hides no markup only while this holds."""
    tags = [tag[0] for tag in documentation_pages.TAG.finditer(BRACKETS.encode())]
    assert any(tag.count(b"<") > 1 for tag in tags)
    for tag in tags:
        assert re.sub(rb"\"[^\"]*\"|'[^']*'", b"", tag).count(b"<") == 1
