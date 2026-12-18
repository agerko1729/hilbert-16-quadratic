import AscendDuetBend261

/-! Every strictly positive ordinary germ reaches a
   strict passive orbit on the septic locus. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles (Params)
open Shelf (room Site)
variable {p : Params} {v : Site} {a b t : ℝ} {x : U}

def heightA (p : Params) (a s : ℝ) := a+(endA p-a)*s
theorem join_place (hp : LargerSide p) (ha : Place p a) (hz : Place p (endA p)) (ht : t∈Icc 0 1) :
    Place p (heightA p a t) ∧ min (room p a) (room p (endA p))≤room p (heightA p a t) := by
  have hk := left_k hp
  have hq := hp.left
  have hr := lt_min ha.room hz.room
  have key {s u : ℝ} (hs : Place p s) (hi : s≤heightA p a t) (hj : heightA p a t≤u)
      (hu : min (room p a) (room p (endA p))≤room p u) :
      Place p (heightA p a t) ∧ min (room p a) (room p (endA p))≤room p (heightA p a t) := by
    have hh : room p u≤room p (heightA p a t) := sub_le_sub_left (mul_le_mul_of_nonneg_left hj hk.le) _
    exact ⟨⟨hs.pos.trans_le hi,hs.lower.trans_le (mul_le_mul_of_nonneg_left hi hq.le),hr.trans_le (hu.trans hh)⟩,hu.trans hh⟩
  rcases le_total a (endA p) with h|h
  · apply key ha _ _ (min_le_right _ _)
    · exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) ht.1)
    unfold heightA
    linarith only [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr h)]
  apply key hz _ _ (min_le_left _ _)
  · unfold heightA
    linarith only [mul_le_mul_of_nonpos_left ht.2 (sub_nonpos.mpr h)]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht.1)

theorem forward_shape (h : LargerSide p) (ht : t≤1) :
    0≤(endA p-a)*curve p (heightA p a t) := by
  have hq := h.left
  have he : 5-(1+2*p.q)*(1+heightA p a t)=(1+2*p.q)*(endA p-a)*(1-t) := by
    unfold heightA endA;field_simp;ring
  have hh := mul_pos_of_neg_of_neg (neg_neg_of_pos (left_k h)) h.theta
  have hu := sub_nonneg.mpr ht
  unfold curve
  rw [he,←mul_div_assoc,show (endA p-a)*(-p.k*p.θ*((1+2*p.q)*(endA p-a)*(1-t)))=
    (-p.k*p.θ)*(1+2*p.q)*(endA p-a)^2*(1-t) by ring]
  exact div_nonneg (by positivity) (sq_nonneg _)

theorem pass (hp : LargerSide p) (ha : Place p a) (hb : 0<b) (hz : Place p (endA p))
    (hv : Contact x (ridge p a b)) : ∃d>0, Contact x (ridge p (endA p) d) := by
  let i := endA p-a
  let r := min (room p a) (room p (endA p))
  have hr : 0<r := lt_min ha.room hz.room
  obtain ⟨K,hK,hI⟩ := exists_gt (max 0 (i/r)) |>.imp fun y hy=>max_lt_iff.mp hy
  let A := heightA p a
  let B := fun s=> b*Real.exp (-K*s)
  let g := fun s=>ridge p (A s) (B s)
  have hA (s : ℝ) : HasDerivAt A i s := by
    change HasDerivAt (fun x=>a+i*x) i s
    simpa only [mul_one] using (((hasDerivAt_id' s).const_mul i).const_add a)
  have hB (s : ℝ) : HasDerivAt B (-(K*B s)) s := by
    apply ((((hasDerivAt_id' s).const_mul (-K)).exp).const_mul b).congr_deriv
    unfold B;ring
  have hpos (s : ℝ) : 0<B s := mul_pos hb (Real.exp_pos _)
  have he (s : ℝ) (hs : s∈Icc 0 1) := join_place hp ha hz hs
  have hm : ∀t∈Icc (0:ℝ) 1,Contact x (g t) := by
    apply follow (g:=g) (by simpa [g,A,B,heightA] using hv)
      (fun t ht=>ridge_cont (he t ht).1 (hA t).continuousAt (hB t).continuousAt)
      (fun _ _=>rfl) (fun t ht=>(ridge_zone hp (he t ht).1 (hpos _).le).flat)
    intro t ht
    obtain ⟨h₁,h₂⟩ := he _ (Ioc_subset_Icc_self ht)
    refine ⟨moves hp h₁ (hpos _).le (hA t) (hB t) (mul_pos hK (hpos t))
      (forward_shape hp ht.2) ?_,ridge_signal hp h₁ (hpos _)⟩
    have hu := ((div_lt_iff₀ hr).mp hI).trans_le (mul_le_mul_of_nonneg_left h₂ hK.le)
    linarith only [mul_lt_mul_of_pos_right hu (hpos t)]
  exact ⟨B 1,hpos _,by simpa [g,A,heightA] using hm 1 ⟨zero_le_one,le_rfl⟩⟩

theorem trim (hp : LargerSide p) (ha : Place p a) (hb : 0<b) (hv : Contact x (ridge p a b)) :
    Carry (param (ridge p a 0)) ∧ ∀d∈Ioc 0 b,Contact x (ridge p a d) := by
  let g := fun s=>ridge p a (-s)
  have h (s : ℝ) (hs : s∈Icc (-b) 0) := ridge_zone hp ha (neg_nonneg.mpr hs.2)
  have hi : ∀t∈Ioc (-b) 0,Maintains g t := by
    intro t ht
    exact moves (A:=fun _ => a) (B:=fun s=> -s) hp ha (neg_nonneg.mpr ht.2)
      (hasDerivAt_const t a) (hasDerivAt_id' t).fun_neg zero_lt_one (by simp) (by simpa using ha.room)
  obtain ⟨hg,hc⟩ := terminal (g:=g) (neg_neg_of_pos hb) (by simpa [g] using hv)
    (fun _ _=>by unfold g ridge;fun_prop) (fun _ _=>rfl) (fun t ht=>(h t ht).flat)
    hi (fun t ht=>ridge_signal hp ha (neg_pos.mpr ht.2))
  refine ⟨by simpa [g] using hc,fun d hd=>?_⟩
  simpa [g] using hg (-d) ⟨neg_le_neg hd.2,neg_neg_of_pos hd.1⟩

def Tipped (x : U) (p : Params) := ∃d>0,Contact x (ridge p (endA p) d)

theorem Contact.positive (h : Contact x v) (hs : 0<Shelf.grade (param v)) :
    Tipped x (param v) := by
  let p := param v
  have hu := (Shelf.grade_eq h.2.focus).symm.trans_ge hs.le
  let w := h.2.zone hu
  obtain ⟨b,hb⟩ := h.2.bed
  have hq := grade_high hb h.2.focus hu
  let d := crest p p.A-p.e
  have hd : 0<d := pos_of_mul_pos_right ((grade_pad w.left_end).symm.trans_gt hs) (sub_nonneg.mpr w.left_end.le)
  apply pass w.toLargerSide w.place hd (end_place w.toLargerSide (by linarith only [hq]))
  have he : ridge p p.A d=v := by
    unfold ridge d
    rw [sub_sub_cancel,←Shelf.grounded h.2.focus]
    rfl
  rwa [he]

end Chambers.Ascend.Duets
