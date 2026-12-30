-- Functions with different abilities as the branches of an `if` whose
-- condition holds the next: each condition is read once where a mistake is
-- inside an operand of its `==`, so this takes a fraction of a second. Read
-- a second time as a proposition, it took twice as long for each level
-- (SW-8195).
import Std (Nat)

ability Zed where
  zed: () → {Zed} Nat

ability Amb where
  amb: () → {Amb} Nat

def onlyZed (n: Nat): {Zed} Nat := zed() + n

def onlyAmb (n: Nat): {Amb} Nat := amb() + n

def deep (n: Nat): Nat :=
  [
    if [
      if [
        if [
          if [
            if [
              if [
                if [
                  if [
                    if [
                      if [
                        if [
                          if [
                            if [
                              if [
                                if [
                                  if [
                                    if [
                                      if [
                                        if [if n == 1 then onlyZed else onlyAmb].length == 1 then onlyZed else onlyAmb
                                      ].length
                                        == 1 then
                                        onlyZed
                                      else onlyAmb
                                    ].length
                                      == 1 then
                                      onlyZed
                                    else onlyAmb
                                  ].length
                                    == 1 then
                                    onlyZed
                                  else onlyAmb
                                ].length
                                  == 1 then
                                  onlyZed
                                else onlyAmb
                              ].length
                                == 1 then
                                onlyZed
                              else onlyAmb
                            ].length
                              == 1 then
                              onlyZed
                            else onlyAmb
                          ].length
                            == 1 then
                            onlyZed
                          else onlyAmb
                        ].length
                          == 1 then
                          onlyZed
                        else onlyAmb
                      ].length
                        == 1 then
                        onlyZed
                      else onlyAmb
                    ].length
                      == 1 then
                      onlyZed
                    else onlyAmb
                  ].length
                    == 1 then
                    onlyZed
                  else onlyAmb
                ].length
                  == 1 then
                  onlyZed
                else onlyAmb
              ].length
                == 1 then
                onlyZed
              else onlyAmb
            ].length
              == 1 then
              onlyZed
            else onlyAmb
          ].length
            == 1 then
            onlyZed
          else onlyAmb
        ].length
          == 1 then
          onlyZed
        else onlyAmb
      ].length
        == 1 then
        onlyZed
      else onlyAmb
    ].length
      == 1 then
      onlyZed
    else onlyAmb
  ].length

test "each list has one" := deep 0 = 1
