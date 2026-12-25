import Std (Bool, List, Nat, Set)
def flat (n: Nat) (s: Set Nat): Bool :=
  n + 0 ∈ s
    && n + 1 ∈ s
    && n + 2 ∈ s
    && n + 3 ∈ s
    && n + 4 ∈ s
    && n + 5 ∈ s
    && n + 6 ∈ s
    && n + 7 ∈ s
    && n + 8 ∈ s
    && n + 9 ∈ s
    && n + 10 ∈ s
    && n + 11 ∈ s
    && n + 12 ∈ s
    && n + 13 ∈ s
    && n + 14 ∈ s
    && n + 15 ∈ s
    && n + 16 ∈ s
    && n + 17 ∈ s
    && n + 18 ∈ s
    && n + 19 ∈ s
    && n + 20 ∈ s
    && n + 21 ∈ s
    && n + 22 ∈ s
    && n + 23 ∈ s
    && n + 24 ∈ s
    && n + 25 ∈ s
    && n + 26 ∈ s
    && n + 27 ∈ s
    && n + 28 ∈ s
    && n + 29 ∈ s
    && n + 30 ∈ s
    && n + 31 ∈ s
    && n + 32 ∈ s
    && n + 33 ∈ s
    && n + 34 ∈ s
    && n + 35 ∈ s
    && n + 36 ∈ s
    && n + 37 ∈ s
    && n + 38 ∈ s
    && n + 39 ∈ s
    && n + 40 ∈ s
    && n + 41 ∈ s
    && n + 42 ∈ s
    && n + 43 ∈ s
    && n + 44 ∈ s
    && n + 45 ∈ s
    && n + 46 ∈ s
    && n + 47 ∈ s
    && n + 48 ∈ s
    && n + 49 ∈ s
    && n + 50 ∈ s
    && n + 51 ∈ s
    && n + 52 ∈ s
    && n + 53 ∈ s
    && n + 54 ∈ s
    && n + 55 ∈ s
    && n + 56 ∈ s
    && n + 57 ∈ s
    && n + 58 ∈ s
    && n + 59 ∈ s
    && n + 60 ∈ s
    && n + 61 ∈ s
    && n + 62 ∈ s
    && n + 63 ∈ s
    && n + 64 ∈ s
    && n + 65 ∈ s
    && n + 66 ∈ s
    && n + 67 ∈ s
    && n + 68 ∈ s
    && n + 69 ∈ s
    && n + 70 ∈ s
    && n + 71 ∈ s
    && n + 72 ∈ s
    && n + 73 ∈ s
    && n + 74 ∈ s
    && n + 75 ∈ s
    && n + 76 ∈ s
    && n + 77 ∈ s
    && n + 78 ∈ s
    && n + 79 ∈ s
    && n + 80 ∈ s
    && n + 81 ∈ s
    && n + 82 ∈ s
    && n + 83 ∈ s
    && n + 84 ∈ s
    && n + 85 ∈ s
    && n + 86 ∈ s
    && n + 87 ∈ s
    && n + 88 ∈ s
    && n + 89 ∈ s
    && n + 90 ∈ s
    && n + 91 ∈ s
    && n + 92 ∈ s
    && n + 93 ∈ s
    && n + 94 ∈ s
    && n + 95 ∈ s
    && n + 96 ∈ s
    && n + 97 ∈ s
    && n + 98 ∈ s
    && n + 99 ∈ s
    && n + 100 ∈ s
    && n + 101 ∈ s
    && n + 102 ∈ s
    && n + 103 ∈ s
    && n + 104 ∈ s
    && n + 105 ∈ s
    && n + 106 ∈ s
    && n + 107 ∈ s
    && n + 108 ∈ s
    && n + 109 ∈ s
    && n + 110 ∈ s
    && n + 111 ∈ s
    && n + 112 ∈ s
    && n + 113 ∈ s
    && n + 114 ∈ s
    && n + 115 ∈ s
    && n + 116 ∈ s
    && n + 117 ∈ s
    && n + 118 ∈ s
    && n + 119 ∈ s
def flatOr (n: Nat) (s: Set Nat): Bool :=
  n + 0 ∈ s
    || n + 1 ∈ s
    || n + 2 ∈ s
    || n + 3 ∈ s
    || n + 4 ∈ s
    || n + 5 ∈ s
    || n + 6 ∈ s
    || n + 7 ∈ s
    || n + 8 ∈ s
    || n + 9 ∈ s
    || n + 10 ∈ s
    || n + 11 ∈ s
    || n + 12 ∈ s
    || n + 13 ∈ s
    || n + 14 ∈ s
    || n + 15 ∈ s
    || n + 16 ∈ s
    || n + 17 ∈ s
    || n + 18 ∈ s
    || n + 19 ∈ s
    || n + 20 ∈ s
    || n + 21 ∈ s
    || n + 22 ∈ s
    || n + 23 ∈ s
    || n + 24 ∈ s
    || n + 25 ∈ s
    || n + 26 ∈ s
    || n + 27 ∈ s
    || n + 28 ∈ s
    || n + 29 ∈ s
    || n + 30 ∈ s
    || n + 31 ∈ s
    || n + 32 ∈ s
    || n + 33 ∈ s
    || n + 34 ∈ s
    || n + 35 ∈ s
    || n + 36 ∈ s
    || n + 37 ∈ s
    || n + 38 ∈ s
    || n + 39 ∈ s
    || n + 40 ∈ s
    || n + 41 ∈ s
    || n + 42 ∈ s
    || n + 43 ∈ s
    || n + 44 ∈ s
    || n + 45 ∈ s
    || n + 46 ∈ s
    || n + 47 ∈ s
    || n + 48 ∈ s
    || n + 49 ∈ s
    || n + 50 ∈ s
    || n + 51 ∈ s
    || n + 52 ∈ s
    || n + 53 ∈ s
    || n + 54 ∈ s
    || n + 55 ∈ s
    || n + 56 ∈ s
    || n + 57 ∈ s
    || n + 58 ∈ s
    || n + 59 ∈ s
    || n + 60 ∈ s
    || n + 61 ∈ s
    || n + 62 ∈ s
    || n + 63 ∈ s
    || n + 64 ∈ s
    || n + 65 ∈ s
    || n + 66 ∈ s
    || n + 67 ∈ s
    || n + 68 ∈ s
    || n + 69 ∈ s
    || n + 70 ∈ s
    || n + 71 ∈ s
    || n + 72 ∈ s
    || n + 73 ∈ s
    || n + 74 ∈ s
    || n + 75 ∈ s
    || n + 76 ∈ s
    || n + 77 ∈ s
    || n + 78 ∈ s
    || n + 79 ∈ s
    || n + 80 ∈ s
    || n + 81 ∈ s
    || n + 82 ∈ s
    || n + 83 ∈ s
    || n + 84 ∈ s
    || n + 85 ∈ s
    || n + 86 ∈ s
    || n + 87 ∈ s
    || n + 88 ∈ s
    || n + 89 ∈ s
    || n + 90 ∈ s
    || n + 91 ∈ s
    || n + 92 ∈ s
    || n + 93 ∈ s
    || n + 94 ∈ s
    || n + 95 ∈ s
    || n + 96 ∈ s
    || n + 97 ∈ s
    || n + 98 ∈ s
    || n + 99 ∈ s
    || n + 100 ∈ s
    || n + 101 ∈ s
    || n + 102 ∈ s
    || n + 103 ∈ s
    || n + 104 ∈ s
    || n + 105 ∈ s
    || n + 106 ∈ s
    || n + 107 ∈ s
    || n + 108 ∈ s
    || n + 109 ∈ s
    || n + 110 ∈ s
    || n + 111 ∈ s
    || n + 112 ∈ s
    || n + 113 ∈ s
    || n + 114 ∈ s
    || n + 115 ∈ s
    || n + 116 ∈ s
    || n + 117 ∈ s
    || n + 118 ∈ s
    || n + 119 ∈ s
def ifFlat (n: Nat) (s: Set Nat): Nat :=
  if n + 0 ∈ s
    && n + 1 ∈ s
    && n + 2 ∈ s
    && n + 3 ∈ s
    && n + 4 ∈ s
    && n + 5 ∈ s
    && n + 6 ∈ s
    && n + 7 ∈ s
    && n + 8 ∈ s
    && n + 9 ∈ s
    && n + 10 ∈ s
    && n + 11 ∈ s
    && n + 12 ∈ s
    && n + 13 ∈ s
    && n + 14 ∈ s
    && n + 15 ∈ s
    && n + 16 ∈ s
    && n + 17 ∈ s
    && n + 18 ∈ s
    && n + 19 ∈ s
    && n + 20 ∈ s
    && n + 21 ∈ s
    && n + 22 ∈ s
    && n + 23 ∈ s
    && n + 24 ∈ s
    && n + 25 ∈ s
    && n + 26 ∈ s
    && n + 27 ∈ s
    && n + 28 ∈ s
    && n + 29 ∈ s
    && n + 30 ∈ s
    && n + 31 ∈ s
    && n + 32 ∈ s
    && n + 33 ∈ s
    && n + 34 ∈ s
    && n + 35 ∈ s
    && n + 36 ∈ s
    && n + 37 ∈ s
    && n + 38 ∈ s
    && n + 39 ∈ s
    && n + 40 ∈ s
    && n + 41 ∈ s
    && n + 42 ∈ s
    && n + 43 ∈ s
    && n + 44 ∈ s
    && n + 45 ∈ s
    && n + 46 ∈ s
    && n + 47 ∈ s
    && n + 48 ∈ s
    && n + 49 ∈ s
    && n + 50 ∈ s
    && n + 51 ∈ s
    && n + 52 ∈ s
    && n + 53 ∈ s
    && n + 54 ∈ s
    && n + 55 ∈ s
    && n + 56 ∈ s
    && n + 57 ∈ s
    && n + 58 ∈ s
    && n + 59 ∈ s then
    1
  else 2
def elses (n: Nat) (s: List Nat): Nat :=
  if n + 0 ∈ s then 0
  else if n + 1 ∈ s then 1
  else if n + 2 ∈ s then 2
  else if n + 3 ∈ s then 3
  else if n + 4 ∈ s then 4
  else if n + 5 ∈ s then 5
  else if n + 6 ∈ s then 6
  else if n + 7 ∈ s then 7
  else if n + 8 ∈ s then 8
  else if n + 9 ∈ s then 9
  else if n + 10 ∈ s then 10
  else if n + 11 ∈ s then 11
  else if n + 12 ∈ s then 12
  else if n + 13 ∈ s then 13
  else if n + 14 ∈ s then 14
  else if n + 15 ∈ s then 15
  else if n + 16 ∈ s then 16
  else if n + 17 ∈ s then 17
  else if n + 18 ∈ s then 18
  else if n + 19 ∈ s then 19
  else if n + 20 ∈ s then 20
  else if n + 21 ∈ s then 21
  else if n + 22 ∈ s then 22
  else if n + 23 ∈ s then 23
  else if n + 24 ∈ s then 24
  else if n + 25 ∈ s then 25
  else if n + 26 ∈ s then 26
  else if n + 27 ∈ s then 27
  else if n + 28 ∈ s then 28
  else if n + 29 ∈ s then 29
  else if n + 30 ∈ s then 30
  else if n + 31 ∈ s then 31
  else if n + 32 ∈ s then 32
  else if n + 33 ∈ s then 33
  else if n + 34 ∈ s then 34
  else if n + 35 ∈ s then 35
  else if n + 36 ∈ s then 36
  else if n + 37 ∈ s then 37
  else if n + 38 ∈ s then 38
  else if n + 39 ∈ s then 39
  else if n + 40 ∈ s then 40
  else if n + 41 ∈ s then 41
  else if n + 42 ∈ s then 42
  else if n + 43 ∈ s then 43
  else if n + 44 ∈ s then 44
  else if n + 45 ∈ s then 45
  else if n + 46 ∈ s then 46
  else if n + 47 ∈ s then 47
  else if n + 48 ∈ s then 48
  else if n + 49 ∈ s then 49
  else if n + 50 ∈ s then 50
  else if n + 51 ∈ s then 51
  else if n + 52 ∈ s then 52
  else if n + 53 ∈ s then 53
  else if n + 54 ∈ s then 54
  else if n + 55 ∈ s then 55
  else if n + 56 ∈ s then 56
  else if n + 57 ∈ s then 57
  else if n + 58 ∈ s then 58
  else if n + 59 ∈ s then 59
  else if n + 60 ∈ s then 60
  else if n + 61 ∈ s then 61
  else if n + 62 ∈ s then 62
  else if n + 63 ∈ s then 63
  else if n + 64 ∈ s then 64
  else if n + 65 ∈ s then 65
  else if n + 66 ∈ s then 66
  else if n + 67 ∈ s then 67
  else if n + 68 ∈ s then 68
  else if n + 69 ∈ s then 69
  else if n + 70 ∈ s then 70
  else if n + 71 ∈ s then 71
  else if n + 72 ∈ s then 72
  else if n + 73 ∈ s then 73
  else if n + 74 ∈ s then 74
  else if n + 75 ∈ s then 75
  else if n + 76 ∈ s then 76
  else if n + 77 ∈ s then 77
  else if n + 78 ∈ s then 78
  else if n + 79 ∈ s then 79
  else if n + 80 ∈ s then 80
  else if n + 81 ∈ s then 81
  else if n + 82 ∈ s then 82
  else if n + 83 ∈ s then 83
  else if n + 84 ∈ s then 84
  else if n + 85 ∈ s then 85
  else if n + 86 ∈ s then 86
  else if n + 87 ∈ s then 87
  else if n + 88 ∈ s then 88
  else if n + 89 ∈ s then 89
  else if n + 90 ∈ s then 90
  else if n + 91 ∈ s then 91
  else if n + 92 ∈ s then 92
  else if n + 93 ∈ s then 93
  else if n + 94 ∈ s then 94
  else if n + 95 ∈ s then 95
  else if n + 96 ∈ s then 96
  else if n + 97 ∈ s then 97
  else if n + 98 ∈ s then 98
  else if n + 99 ∈ s then 99
  else if n + 100 ∈ s then 100
  else if n + 101 ∈ s then 101
  else if n + 102 ∈ s then 102
  else if n + 103 ∈ s then 103
  else if n + 104 ∈ s then 104
  else if n + 105 ∈ s then 105
  else if n + 106 ∈ s then 106
  else if n + 107 ∈ s then 107
  else if n + 108 ∈ s then 108
  else if n + 109 ∈ s then 109
  else if n + 110 ∈ s then 110
  else if n + 111 ∈ s then 111
  else if n + 112 ∈ s then 112
  else if n + 113 ∈ s then 113
  else if n + 114 ∈ s then 114
  else if n + 115 ∈ s then 115
  else if n + 116 ∈ s then 116
  else if n + 117 ∈ s then 117
  else if n + 118 ∈ s then 118
  else if n + 119 ∈ s then 119
  else 0
def ranges (n: Nat): Nat :=
  if n ∈ 0 ..< 3 then 0
  else if n ∈ 3 ..< 6 then 1
  else if n ∈ 6 ..< 9 then 2
  else if n ∈ 9 ..< 12 then 3
  else if n ∈ 12 ..< 15 then 4
  else if n ∈ 15 ..< 18 then 5
  else if n ∈ 18 ..< 21 then 6
  else if n ∈ 21 ..< 24 then 7
  else if n ∈ 24 ..< 27 then 8
  else if n ∈ 27 ..< 30 then 9
  else if n ∈ 30 ..< 33 then 10
  else if n ∈ 33 ..< 36 then 11
  else if n ∈ 36 ..< 39 then 12
  else if n ∈ 39 ..< 42 then 13
  else if n ∈ 42 ..< 45 then 14
  else if n ∈ 45 ..< 48 then 15
  else if n ∈ 48 ..< 51 then 16
  else if n ∈ 51 ..< 54 then 17
  else if n ∈ 54 ..< 57 then 18
  else if n ∈ 57 ..< 60 then 19
  else if n ∈ 60 ..< 63 then 20
  else if n ∈ 63 ..< 66 then 21
  else if n ∈ 66 ..< 69 then 22
  else if n ∈ 69 ..< 72 then 23
  else if n ∈ 72 ..< 75 then 24
  else if n ∈ 75 ..< 78 then 25
  else if n ∈ 78 ..< 81 then 26
  else if n ∈ 81 ..< 84 then 27
  else if n ∈ 84 ..< 87 then 28
  else if n ∈ 87 ..< 90 then 29
  else if n ∈ 90 ..< 93 then 30
  else if n ∈ 93 ..< 96 then 31
  else if n ∈ 96 ..< 99 then 32
  else if n ∈ 99 ..< 102 then 33
  else if n ∈ 102 ..< 105 then 34
  else if n ∈ 105 ..< 108 then 35
  else if n ∈ 108 ..< 111 then 36
  else if n ∈ 111 ..< 114 then 37
  else if n ∈ 114 ..< 117 then 38
  else if n ∈ 117 ..< 120 then 39
  else if n ∈ 120 ..< 123 then 40
  else if n ∈ 123 ..< 126 then 41
  else if n ∈ 126 ..< 129 then 42
  else if n ∈ 129 ..< 132 then 43
  else if n ∈ 132 ..< 135 then 44
  else if n ∈ 135 ..< 138 then 45
  else if n ∈ 138 ..< 141 then 46
  else if n ∈ 141 ..< 144 then 47
  else if n ∈ 144 ..< 147 then 48
  else if n ∈ 147 ..< 150 then 49
  else if n ∈ 150 ..< 153 then 50
  else if n ∈ 153 ..< 156 then 51
  else if n ∈ 156 ..< 159 then 52
  else if n ∈ 159 ..< 162 then 53
  else if n ∈ 162 ..< 165 then 54
  else if n ∈ 165 ..< 168 then 55
  else if n ∈ 168 ..< 171 then 56
  else if n ∈ 171 ..< 174 then 57
  else if n ∈ 174 ..< 177 then 58
  else if n ∈ 177 ..< 180 then 59
  else if n ∈ 180 ..< 183 then 60
  else if n ∈ 183 ..< 186 then 61
  else if n ∈ 186 ..< 189 then 62
  else if n ∈ 189 ..< 192 then 63
  else if n ∈ 192 ..< 195 then 64
  else if n ∈ 195 ..< 198 then 65
  else if n ∈ 198 ..< 201 then 66
  else if n ∈ 201 ..< 204 then 67
  else if n ∈ 204 ..< 207 then 68
  else if n ∈ 207 ..< 210 then 69
  else if n ∈ 210 ..< 213 then 70
  else if n ∈ 213 ..< 216 then 71
  else if n ∈ 216 ..< 219 then 72
  else if n ∈ 219 ..< 222 then 73
  else if n ∈ 222 ..< 225 then 74
  else if n ∈ 225 ..< 228 then 75
  else if n ∈ 228 ..< 231 then 76
  else if n ∈ 231 ..< 234 then 77
  else if n ∈ 234 ..< 237 then 78
  else if n ∈ 237 ..< 240 then 79
  else if n ∈ 240 ..< 243 then 80
  else if n ∈ 243 ..< 246 then 81
  else if n ∈ 246 ..< 249 then 82
  else if n ∈ 249 ..< 252 then 83
  else if n ∈ 252 ..< 255 then 84
  else if n ∈ 255 ..< 258 then 85
  else if n ∈ 258 ..< 261 then 86
  else if n ∈ 261 ..< 264 then 87
  else if n ∈ 264 ..< 267 then 88
  else if n ∈ 267 ..< 270 then 89
  else if n ∈ 270 ..< 273 then 90
  else if n ∈ 273 ..< 276 then 91
  else if n ∈ 276 ..< 279 then 92
  else if n ∈ 279 ..< 282 then 93
  else if n ∈ 282 ..< 285 then 94
  else if n ∈ 285 ..< 288 then 95
  else if n ∈ 288 ..< 291 then 96
  else if n ∈ 291 ..< 294 then 97
  else if n ∈ 294 ..< 297 then 98
  else if n ∈ 297 ..< 300 then 99
  else if n ∈ 300 ..< 303 then 100
  else if n ∈ 303 ..< 306 then 101
  else if n ∈ 306 ..< 309 then 102
  else if n ∈ 309 ..< 312 then 103
  else if n ∈ 312 ..< 315 then 104
  else if n ∈ 315 ..< 318 then 105
  else if n ∈ 318 ..< 321 then 106
  else if n ∈ 321 ..< 324 then 107
  else if n ∈ 324 ..< 327 then 108
  else if n ∈ 327 ..< 330 then 109
  else if n ∈ 330 ..< 333 then 110
  else if n ∈ 333 ..< 336 then 111
  else if n ∈ 336 ..< 339 then 112
  else if n ∈ 339 ..< 342 then 113
  else if n ∈ 342 ..< 345 then 114
  else if n ∈ 345 ..< 348 then 115
  else if n ∈ 348 ..< 351 then 116
  else if n ∈ 351 ..< 354 then 117
  else if n ∈ 354 ..< 357 then 118
  else if n ∈ 357 ..< 360 then 119
  else 0
def rangesOr (n: Nat): Bool :=
  n ∈ 0 ..< 2
    || n ∈ 3 ..< 5
    || n ∈ 6 ..< 8
    || n ∈ 9 ..< 11
    || n ∈ 12 ..< 14
    || n ∈ 15 ..< 17
    || n ∈ 18 ..< 20
    || n ∈ 21 ..< 23
    || n ∈ 24 ..< 26
    || n ∈ 27 ..< 29
    || n ∈ 30 ..< 32
    || n ∈ 33 ..< 35
    || n ∈ 36 ..< 38
    || n ∈ 39 ..< 41
    || n ∈ 42 ..< 44
    || n ∈ 45 ..< 47
    || n ∈ 48 ..< 50
    || n ∈ 51 ..< 53
    || n ∈ 54 ..< 56
    || n ∈ 57 ..< 59
    || n ∈ 60 ..< 62
    || n ∈ 63 ..< 65
    || n ∈ 66 ..< 68
    || n ∈ 69 ..< 71
    || n ∈ 72 ..< 74
    || n ∈ 75 ..< 77
    || n ∈ 78 ..< 80
    || n ∈ 81 ..< 83
    || n ∈ 84 ..< 86
    || n ∈ 87 ..< 89
    || n ∈ 90 ..< 92
    || n ∈ 93 ..< 95
    || n ∈ 96 ..< 98
    || n ∈ 99 ..< 101
    || n ∈ 102 ..< 104
    || n ∈ 105 ..< 107
    || n ∈ 108 ..< 110
    || n ∈ 111 ..< 113
    || n ∈ 114 ..< 116
    || n ∈ 117 ..< 119
    || n ∈ 120 ..< 122
    || n ∈ 123 ..< 125
    || n ∈ 126 ..< 128
    || n ∈ 129 ..< 131
    || n ∈ 132 ..< 134
    || n ∈ 135 ..< 137
    || n ∈ 138 ..< 140
    || n ∈ 141 ..< 143
    || n ∈ 144 ..< 146
    || n ∈ 147 ..< 149
    || n ∈ 150 ..< 152
    || n ∈ 153 ..< 155
    || n ∈ 156 ..< 158
    || n ∈ 159 ..< 161
    || n ∈ 162 ..< 164
    || n ∈ 165 ..< 167
    || n ∈ 168 ..< 170
    || n ∈ 171 ..< 173
    || n ∈ 174 ..< 176
    || n ∈ 177 ..< 179
    || n ∈ 180 ..< 182
    || n ∈ 183 ..< 185
    || n ∈ 186 ..< 188
    || n ∈ 189 ..< 191
    || n ∈ 192 ..< 194
    || n ∈ 195 ..< 197
    || n ∈ 198 ..< 200
    || n ∈ 201 ..< 203
    || n ∈ 204 ..< 206
    || n ∈ 207 ..< 209
    || n ∈ 210 ..< 212
    || n ∈ 213 ..< 215
    || n ∈ 216 ..< 218
    || n ∈ 219 ..< 221
    || n ∈ 222 ..< 224
    || n ∈ 225 ..< 227
    || n ∈ 228 ..< 230
    || n ∈ 231 ..< 233
    || n ∈ 234 ..< 236
    || n ∈ 237 ..< 239
    || n ∈ 240 ..< 242
    || n ∈ 243 ..< 245
    || n ∈ 246 ..< 248
    || n ∈ 249 ..< 251
    || n ∈ 252 ..< 254
    || n ∈ 255 ..< 257
    || n ∈ 258 ..< 260
    || n ∈ 261 ..< 263
    || n ∈ 264 ..< 266
    || n ∈ 267 ..< 269
    || n ∈ 270 ..< 272
    || n ∈ 273 ..< 275
    || n ∈ 276 ..< 278
    || n ∈ 279 ..< 281
    || n ∈ 282 ..< 284
    || n ∈ 285 ..< 287
    || n ∈ 288 ..< 290
    || n ∈ 291 ..< 293
    || n ∈ 294 ..< 296
    || n ∈ 297 ..< 299
    || n ∈ 300 ..< 302
    || n ∈ 303 ..< 305
    || n ∈ 306 ..< 308
    || n ∈ 309 ..< 311
    || n ∈ 312 ..< 314
    || n ∈ 315 ..< 317
    || n ∈ 318 ..< 320
    || n ∈ 321 ..< 323
    || n ∈ 324 ..< 326
    || n ∈ 327 ..< 329
    || n ∈ 330 ..< 332
    || n ∈ 333 ..< 335
    || n ∈ 336 ..< 338
    || n ∈ 339 ..< 341
    || n ∈ 342 ..< 344
    || n ∈ 345 ..< 347
    || n ∈ 348 ..< 350
    || n ∈ 351 ..< 353
    || n ∈ 354 ..< 356
    || n ∈ 357 ..< 359
