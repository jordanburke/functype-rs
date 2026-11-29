import recommended from "eslint-config-functype/recommended"
import testOverrides from "eslint-config-functype/test-overrides"
import functype from "eslint-plugin-functype"

export default [
  { ignores: ["dist/**", "node_modules/**", "eslint.config.mjs"] },
  recommended,
  testOverrides,
  functype.configs.recommended,
]
