# Closed U32 arithmetic in ordinary runnable main

This candidate adds an opt-in route for **closed** U32 arithmetic in the ordinary
runnable-main compiler. The arithmetic result is established before Systems
projection. The existing scalar lowering still materializes its value; it does
not gain dynamic arithmetic, new operations, checked outcomes or target-specific
wraparound. This design makes no claim about Rocq proof closure or other numeric
types, general callable contracts or provider/runtime-choice entry points.

## Source and routing

Use one canonical `component main provides U32` with no input, imports or
requirements. The body contains zero or more single-name `let` bindings,
followed by exactly one final `return`. All those statements end with a
semicolon. Parentheses group expressions. The only operands are in-range U32
decimal literals, references to previously established bindings and closed
expressions using plain `+`, `-` and `*`.

```phil
component main provides U32 {
    let principal = 10;
    let increment = 20;
    let subtotal = principal + increment;
    let adjusted = subtotal - 9;
    let answer = adjusted * 2;
    return answer;
}
```

The original lexer, before any normalization, selects this route if any original
symbol token is `+`, `-`, `*`, `/`, `%`, `<<`, `>>` or `;`. Some of
these tokens intentionally select the route but cannot be admitted. Once
selected, there is no fallback. For example, `return 42;` is a closed U32
statement even without a binary operation. The old semicolon-free
`return 42` is still the ordinary v3 fragment. Tokens hidden in strings or
comments do not select a route. On original-lexer failure, a complete genuine
legacy parse with the original envelope and scalar literal/name or Unit-only
body shape can still enter the old checks, preserving old lexical adjacency.
No partially parsed input acquires that exception.

Matching structural grammar is necessary, not sufficient. Every claimed
original token is accounted for by the bounded header/body and expression
skeleton; for example `x()`, `x[]` and `x[]()` cannot impersonate the single
located token constituting a bare name. Source points include trailing trivia.
Arithmetic is unbounded mathematical `Integer` at the checker boundary, with
existing Core authorities establishing representability at **each** calculation
site. Thus `(4294967295 + 1) - 1` refuses even if a later arithmetic rewrite
would produce an in-range result. The same applies to unused invalid bindings
and to invalid arguments multiplied by zero.

## Evidence and projection

Producer and verifier derive the required stage ID from original source before
using a supplied artifact to check values: v3 is
`surface-to-systems/runnable-main/v3`, and this route is
`surface-to-systems/runnable-main/closed-u32-arithmetic/v1`. Returning the same
integer on opposite routes does not make their artifacts interchangeable.

An admitted let whose root is not a name materializes one literal definition
with its source name identity. A grouped name is still an alias and contributes
no additional definition. Returning a name reuses its exact value identity;
returning an expression without a name at its root contributes only
`synthetic.return.value.0`. Intermediate computations appear in the evidence,
not as invented SSA definitions. Types and all values are exact U32; the checked
projection has no residual logical obligations, resource state or failure
edge.

Lineage row order records the source header, complete declaration, every ordered
expression occurrence, binding, return and empty residual state. The half-open
token ordinal and Unicode Text extents have separately calculated UTF-8 byte
extents. Row ordinal is part of the encoding, and the verifier compares the raw
row order and whole expected Systems artifact, not just its hash. The verifier
uses its own fresh source traversal and independently rebuilds the exact
projection rather than consulting the candidate's values, identity links,
trace or digests. Both routes continue through the existing generic verification
boundaries where applicable.

The `Text` API commits its exact UTF-8 re-encoding. An executable qualification
must independently preserve original file bytes, strictly decode UTF-8 without
replacement or newline/BOM normalization, and reconcile the actual CLI read
path. A Text digest alone is not evidence of arbitrary file-read bytes.

## Qualification boundary

The focused existing test target is `cabal test phil-runnable-tests`. It
covers range boundaries, grouping and precedence, alias/root identity,
operator-free routing, unsupported inputs, exact lineage for a fixed source
witness, UTF-8 offsets and artifact mutations. These fixtures carry independently
specified results; they do not prove native machine behavior. Existing target
profiles and legacy Unit and scalar fixtures retain their old scope.

For later x86-64 Linux qualification, independently collect the actual verified
LLVM module/text and then original O0 and O2 objects, linked with the admitted
full-width observer. The observed value must be the actual unsigned 32-bit
return, recorded as all eight lowercase hexadecimal digits, not shell status
or recomputation. For example, 256 and 2147483648 both have low byte zero but
must be observed as `00000100` and `80000000`. Exact artifact identity,
toolchain, probe ABI, independent source expectation and replay are separate
qualification evidence. Darwin target lowering identity is not a cross-target
native execution claim. A green build or draft PR does not establish integration
or protected merge readiness.
