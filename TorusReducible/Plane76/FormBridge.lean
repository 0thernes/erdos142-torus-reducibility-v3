-- SPDX-License-Identifier: Apache-2.0
module

public import TorusReducible.Plane76.FormChecks

@[expose] public section

namespace TorusReducible.Plane.FormBridge

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def bits (m : Nat) (x : Pt3) := m.testBit (capIndex x)

theorem memPt {i : Nat} (hi : i < 27) : pt i ∈ ptsF3 := by
  apply mem_ptsF3.mpr
  unfold pt
  simp only
  omega

theorem ptIndex {i : Nat} (_hi : i < 27) : capIndex (pt i) = i := by
  unfold capIndex pt
  simp only
  omega

theorem code_decode {m : Nat} (h : m < 134217728) : capCode (bits m) = m := by
  have bound : capCode (bits m) < 2^27 := by
    have hi : capCode (fun _ => true) < 2^27 := by decide +kernel
    refine Nat.lt_of_le_of_lt (listSum_le ?_) hi
    intro p _
    simp
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases lo : i < 27
  · have e := capCode_bit (bits m) (memPt lo)
    unfold bits at e
    rw [ptIndex lo] at e
    exact e
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 27 ≤ i)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show m < 2^27 from h) le)]

theorem shift_info {i : Nat} (hi : i < 78) {t : Pt3} (ht : t ∈ ptsF3) :
    rep i ∈ Join.forms ∧ rep i ≤ moved (27*i+capIndex t) ∧
    moved (27*i+capIndex t) < 134217728 ∧
    ∀ p ∈ ptsF3, bits (moved (27*i+capIndex t)) p = bits (rep i) (add3 p t) := by
  have r := List.all_eq_true.mp validShifts i (List.mem_range.mpr hi)
  simp only [shiftsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at r
  exact ⟨r.1,(r.2 t ht).1.1,(r.2 t ht).1.2,(r.2 t ht).2⟩

theorem canonical_of_shift {i : Nat} (hi : i < 78) (T : Pt3 → Bool) (s : Pt3)
    (he : ∀ p ∈ ptsF3, T p = bits (rep i) (add3 p s)) :
    canonCode T = rep i := by
  apply Nat.le_antisymm
  · refine Nat.le_trans (canon_min T _ (neg3_mem s)) ?_
    have h := shift_info hi (t := (0,0,0)) (by decide)
    have hb : rep i < 134217728 := Nat.lt_of_le_of_lt h.2.1 h.2.2.1
    suffices capCode (fun p => T (plusPoint p (neg3 s))) = capCode (bits (rep i)) by
      rw [this,code_decode hb]
      exact Nat.le_refl _
    apply capCode_eq.mpr
    intro p hp
    change T (sub3 p s) = _
    rw [he _ (sub3_mem _ _), add3_sub3_cancel hp]
  · obtain ⟨u,hu,hc⟩ := canon_witness T
    have h := shift_info hi (add3_mem u s)
    have eq : capCode (fun p => T (add3 p u)) =
        capCode (bits (moved (27*i+capIndex (add3 u s)))) := by
      apply capCode_eq.mpr
      intro p hp
      rw [he _ (add3_mem _ _),add3_assoc,h.2.2.2 p hp]
    change capCode (fun p => T (add3 p u)) = canonCode T at hc
    rw [← hc,eq,code_decode h.2.2.1]
    exact h.2.1

theorem plane_bit {a p : Pt3} (ha : a ∈ ptsF3) (hp : p ∈ ptsF3)
    {d : Nat} (hd : d < 3) :
    (plane a d).testBit (capIndex p) = decide (dot a p = d) := by
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp planesOK a ha) d (List.mem_range.mpr hd)) p hp)

private def evaluate (x y z : Nat) :=
  (((decide (x = 0) && (decide (y = 0) || decide (y = 1))) ||
     (decide (x = 1) && decide (y = 0))) && (decide (z = 0) || decide (z = 1))) ||
  (((decide (x = 1) && (decide (y = 1) || decide (y = 2))) ||
     (decide (x = 2) && decide (y = 1))) && decide (z = 2))

theorem image_bit {a b c p : Pt3} (ha : a ∈ ptsF3) (hb : b ∈ ptsF3)
    (hc : c ∈ ptsF3) (hp : p ∈ ptsF3) :
    cap9Witness (applyRows a b c p) = bits (imageCode a b c) p := by
  have aux : (ptsF3.all fun q => cap9Witness q == evaluate q.1 q.2.1 q.2.2) = true :=
    by decide +kernel
  have hq : applyRows a b c p ∈ ptsF3 := mem_ptsF3.mpr
    ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩
  rw [beq_iff_eq.mp (List.all_eq_true.mp aux _ hq)]
  simp only [applyRows, evaluate, bits, imageCode, Nat.testBit_and, Nat.testBit_or,
    plane_bit ha hp (d:=0) (by decide), plane_bit ha hp (d:=1) (by decide),
    plane_bit ha hp (d:=2) (by decide), plane_bit hb hp (d:=0) (by decide),
    plane_bit hb hp (d:=1) (by decide), plane_bit hb hp (d:=2) (by decide),
    plane_bit hc hp (d:=0) (by decide), plane_bit hc hp (d:=1) (by decide),
    plane_bit hc hp (d:=2) (by decide)]

  rfl

private def row (u v w : Nat) : Pt3 := (u%3,v%3,w%3)
private theorem row_mem (u v w : Nat) : row u v w ∈ ptsF3 :=
  mem_ptsF3.mpr ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

private theorem dot_row (u v w : Nat) (p : Pt3) :
    dot (row u v w) p = (u*p.1 + v*p.2.1 + w*p.2.2)%3 := by
  simp only [dot,row]
  rw [Nat.add_mod, Nat.add_mod (u*p.1 + _), Nat.add_mod (u%3*p.1), Nat.add_mod (u*p.1)]
  simp only [Nat.mul_mod (u%3),Nat.mul_mod (v%3),Nat.mul_mod (w%3),
    Nat.mod_mod,Nat.mul_mod u,Nat.mul_mod v,Nat.mul_mod w]

theorem rows_exist (M : Mat3) :
    ∃ a ∈ ptsF3, ∃ b ∈ ptsF3, ∃ c ∈ ptsF3, ∀ p, applyRows a b c p = matMulPt M p := by
  refine ⟨row M.m00 M.m01 M.m02,row_mem _ _ _,row M.m10 M.m11 M.m12,
    row_mem _ _ _,row M.m20 M.m21 M.m22,row_mem _ _ _,?_⟩
  intro p
  simp only [applyRows,dot_row,matMulPt]

theorem rows_certificate (A : GL3) :
    ∃ i, i < 78 ∧ ∃ t ∈ ptsF3, ∀ p ∈ ptsF3,
      cap9Witness (matMulPt A.M p) = bits (rep i) (add3 p t) := by
  obtain ⟨a,ha,b,hb,c,hc,rows⟩ := rows_exist A.M
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp validRows a ha) b hb) c hc
  unfold checkRows at ok
  let j := hint a b c
  by_cases hj : j < 2106
  · have eq : imageCode a b c = moved j := by
      change (if j < 2106 then decide (imageCode a b c = moved j) else _) = true at ok
      rw [ite_eq_left hj] at ok
      exact of_decide_eq_true ok
    have hi : j/27 < 78 := by omega
    have ht := memPt (i := j%27) (by omega)
    have sh := (shift_info hi ht).2.2.2
    refine ⟨_,hi,_,ht,?_⟩
    intro p hp
    have hsum : 27 * (j/27) + capIndex (pt (j%27)) = j := by
      rw [ptIndex (by omega)]
      omega
    rw [hsum] at sh
    rw [← rows, image_bit ha hb hc hp,eq,sh p hp]
  · have bad : 2106 < j ∧ j < 2133 ∧ applyRows a b c (pt (j-2106)) = (0,0,0) := by
      simp only [ite_eq_right (show ¬hint a b c < 2106 from hj),decide_eq_true_eq] at ok
      exact ok
    have hlt : j - 2106 < 27 := by omega
    have hz := A.hleft _ (memPt hlt)
    rw [← rows,bad.2.2,matMulPt_zero] at hz
    have contradiction := congrArg capIndex hz
    rw [ptIndex hlt] at contradiction
    change 0 = j - 2106 at contradiction
    omega

theorem nine_forms {T : Pt3 → Bool} (hc : IsCapF3 T) (h9 : countList ptsF3 T = 9) :
    canonCode T ∈ Join.forms := by
  obtain ⟨A,b,h⟩ := cap9_agl_to_cap9Witness hc h9
  obtain ⟨i,hi,t,ht,H⟩ := rows_certificate A
  let b' := add3 (0,0,0) b
  have hb' : b' ∈ ptsF3 := add3_mem _ _
  let s := matMulPt A.inv b'
  have offset : matMulPt A.M s = b' := A.hright _ hb'
  have e : ∀ p ∈ ptsF3, T p = bits (rep i) (add3 p (add3 s t)) := by
    intro p hp
    have ha : affApply A.M b p = matMulPt A.M (add3 p s) := by
      rw [matMulPt_add,offset]
      unfold affApply b'
      rw [← add3_assoc, add3_zero_right (matMulPt_mem _ _)]
    rw [← affImg_apply A b T p hp,h _ (affApply_mem _ _ _), ha, H _ (add3_mem _ _), add3_assoc]
  rw [canonical_of_shift hi T _ e]
  exact (shift_info hi ht).1

theorem nine_catalogue_subset : catalogue 9 ⊆ Join.forms := by
  intro n hn
  obtain ⟨T,hc,h9,rfl⟩ := catalogue_iff.mp hn
  exact nine_forms hc h9

theorem forms_shape : Join.forms.length = 78 ∧ Join.forms.Nodup := by decide +kernel

theorem nine_index_bound {T : Pt3 → Bool} (hc : IsCapF3 T)
    (h9 : countList ptsF3 T = 9) : Join.forms.idxOf (canonCode T) < 78 := by
  rw [← forms_shape.1]
  exact List.idxOf_lt_length_iff.mpr (nine_forms hc h9)

end TorusReducible.Plane.FormBridge
