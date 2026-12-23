namespace BrTaxChecks.Certificates

/-!
Gerado por `scripts/15_rastreabilidade.py`; não editar à mão.

Dispositivos citados nos modelos, com o hash do texto no registro
(`data/ast_json/all_nodes.json`). A conferência é feita por `tests/test_rastreabilidade.py`:
se o texto de um dispositivo mudar num novo snapshot, o teste aponta os modelos que o citam.
-/

/-- (ID do dispositivo, status no registro, hash do texto). -/
def fontes : List (String × String × String) := [
  ("ADCT:art.128", "active", "f018fdfdc2c7d8fb"),
  ("ADCT:art.129", "active", "4ba076b0e13b1b63"),
  ("ADCT:art.134:par.3:inc.I", "active", "95c308ca1613e5a5"),
  ("ADCT:art.88", "active", "f5be26af112482af"),
  ("CF88:art.155:par.2:inc.VI", "active", "9c5a72460e57b275"),
  ("DEC12955:art.602", "active", "cc75e6f202292270"),
  ("DEC12955:art.603", "active", "99ae81b7488368c6"),
  ("DEL406:art.9:par.1", "active", "592b707023b87416"),
  ("LC116:art.8-A", "active", "4386ac42c3f94c64"),
  ("LC116:art.8-B", "active", "a5701da97fe662a3"),
  ("LC87:art.20:par.5", "active", "a71e0b85b9a2c7e6"),
  ("LC87:art.31-A", "active", "b5cebffff8c3ba1f"),
  ("LCP214:art.378", "active", "28e033bb9ca3d0dd"),
  ("LCP214:art.379", "active", "43350d034cef6102"),
  ("LCP214:art.384", "active", "f087c8921e66529a"),
  ("LCP214:art.408:par.3", "active", "e07c3a711c7197a8"),
  ("LCP214:art.544:inc.III", "active", "d9eed090e60987b0"),
  ("LEI10637:art.3", "active", "a11ccd4386ad38fe"),
  ("LEI10833:art.3", "active", "cdc54a2bb5f05ff2"),
  ("LEI9718:art.3:par.2:inc.I", "active", "6728f46026d5158d")
]

end BrTaxChecks.Certificates
