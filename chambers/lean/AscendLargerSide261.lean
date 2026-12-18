import AscendLarger261
import AscendLargerChart261
import AscendMatch261

/-! The principal source lies on the upper side in the larger
saddle chart, with strict inequalities and the direction of
time unchanged. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open Offset (Raw)
open FourCycles (Params)
variable {x : U} {m : Plane}

structure LargerSide (p : Params) : Prop where
  pos : 0<p.A
  left : 0<p.q
  right : p.q<1
  contrast : 0<1+4*p.k*p.C
  theta : p.θ<0

theorem LargerSide.hp {p : Params} (h : LargerSide p) : p.saddleRange :=
  p.saddleRange_of_positive h.pos h.left h.right

theorem Stack.larger_source {p : Params} (t : Stack p m) (h : LargerSide p) :
    0<p.field.trace m ∧ p.α<0 := by
  have hm : m∈p.field.marks := by
    change (p.field.nest m).Nonempty
    by_contra! he
    have hv := t.count
    rw [he] at hv
    norm_num at hv
  rcases Params.sign_of_upper_mark h.hp t.low.pos hm with ⟨hs,_⟩|⟨hs,_⟩|hf
  · exact (ChamberInputs.larger_count h.pos h.left (sub_pos.mpr h.right)
      h.contrast h.theta t.low.pos hs t.count).elim
  · exact (t.strong hs).elim
  exact hf

theorem raw_larger {p : Raw} (hq : 0<p.q) (hk : p.q<1) (hg : 0<p.B^2+4*(1-p.q)*p.C)
    (hs : (Tests.chart p).score<0) (hz : (p.make,m)∈fired) (hy : 0<m.2)
    (hj : JoinedIn U x.val (reflect p.make)) :
    ∃ (z : Params) (a : Plane), LargerSide z ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (reflect (model z)) := by
  have hB : p.B≠0 := by
    have hi := (Tests.chart p).score_gap
    change 4*(Tests.chart p).score=(1+2*p.q)^2*(p.B^2+4*(1-p.q)*p.C)-p.B^2 at hi
    have hv := mul_pos (show 0<(1+2*p.q)^2 by positivity) hg
    intro he
    nlinarith only [hv,hs,hi,he]
  have ht : 0<tr p.make m := by simpa using hz.1.2
  have hN := raw_positive hq hk hB (no_flat hz) hy ht.ne' hz.2.2
  obtain ⟨w⟩ := Tests.roots hN
  obtain ⟨s⟩ := strong_model w hy hz.1.1 ht.ne' hz.2.2
  have hp : LargerSide w.params := by
    refine ⟨div_pos w.hr w.hs,hq,hk,?_,score_strict w hq hk hs⟩
    change 0<1+4*(1-p.q)*(p.C/p.B^2)
    rw [show 1+4*(1-p.q)*(p.C/p.B^2)=(p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_pos hg (sq_pos_of_ne_zero hB)
  have hs := (s.larger_source hp).1
  rw [Tests.Roots.scalar] at hs
  rw [←field_trace,Tests.spec] at ht
  have hb := pos_of_mul_pos_left hs ht.le
  exact ⟨_,_,hp,⟨s⟩,hj.trans (reflected_path _ (directed_model w hb hz.2.1))⟩

theorem larger_frame (hz : (x.val,m)∈Lane) (hl : leadingTag x.val=2) (h₃ : angularTag x.val=3) :
    ∃ (z : Params) (a : Plane), LargerSide z ∧ Nonempty (Stack z a) ∧
      JoinedIn U x.val (reflect (model z)) := by
  obtain ⟨p,a,h,hy,hj,hq,hk,hg,hs⟩ := larger_down hz hl h₃
  obtain ⟨c,hg,ht,hv,hu⟩ := larger_c h hq hk hg hs
  exact raw_larger (p:=varyC p a c) hq hk hg ht hv hy (hj.trans (reflected_path _ hu))

end Chambers.Ascend
