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
  ("CF88:art.146", "active", "5cee29b2e919b3d7"),
  ("CF88:art.150:inc.I", "active", "6ff548596ced2248"),
  ("CF88:art.155:par.2:inc.VI", "active", "9c5a72460e57b275"),
  ("CF88:art.5:inc.II", "active", "02fccd41a16ac680"),
  ("CTN:art.101", "active", "1ae056cc5c088096"),
  ("CTN:art.105", "active", "a4768c2ca797c9f8"),
  ("CTN:art.106:inc.II:al.c", "active", "01991000a7ad1dcd"),
  ("CTN:art.107", "active", "226f84d20b290170"),
  ("CTN:art.108", "active", "cc46426ca4ad3a63"),
  ("CTN:art.108:par.1", "active", "28d7f7aeef468c8b"),
  ("CTN:art.108:par.2", "active", "760780e8d3a663bc"),
  ("CTN:art.109", "active", "8e38b8a0b4730a7e"),
  ("CTN:art.110", "active", "57deb7453e31079e"),
  ("CTN:art.111", "active", "0fed71aaf625fdea"),
  ("CTN:art.112", "active", "18980ee33500bcc3"),
  ("CTN:art.113-A", "active", "572632bcf29eb1ff"),
  ("CTN:art.146", "active", "400403ba0ca11ea8"),
  ("CTN:art.97", "active", "9f44cc4049c46089"),
  ("CTN:art.97:inc.I", "active", "56d906fe5b268393"),
  ("CTN:art.99", "active", "d84a3024e1b77f38"),
  ("DEC12955:art.602", "active", "cc75e6f202292270"),
  ("DEC12955:art.603", "active", "99ae81b7488368c6"),
  ("DEC9830:art.2:par.2", "active", "4b7170867a492382"),
  ("DEC9830:art.3:par.3", "active", "cac4fef17700cf3f"),
  ("DEL406:art.9:par.1", "active", "592b707023b87416"),
  ("DEL4657:art.1", "active", "938e7e73ab9d953f"),
  ("DEL4657:art.1:par.3", "active", "d7081c1937fee7d1"),
  ("DEL4657:art.1:par.4", "active", "b84d40434fc5fa7a"),
  ("DEL4657:art.20", "active", "d3619598f8b3aa37"),
  ("DEL4657:art.20:par.unico", "active", "3c2179162a46f248"),
  ("DEL4657:art.24", "active", "7941e8dca82873dc"),
  ("DEL4657:art.2:par.1", "active", "ea11d3a005d9e76c"),
  ("DEL4657:art.2:par.2", "active", "921ef8ae0615de9c"),
  ("DEL4657:art.2:par.3", "active", "c46a64027f1ee17c"),
  ("DEL4657:art.4", "active", "c81caf670d31aece"),
  ("DEL4657:art.5", "active", "7b6b92ab2703146b"),
  ("DEL4657:art.6", "active", "2e78d3256394c339"),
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
