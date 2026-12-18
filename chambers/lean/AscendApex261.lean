import AscendSectors261
import AscendCounts261

/-! Only one normalized family can support a nest of three
and a second occupied nest. -/
open Set
noncomputable section
namespace Chambers.Ascend
open Chambers.Affine
open Bautin (Lane model)
open FourCycles Saddle
variable {p : Params} {m : Plane} {x : U}

theorem mirror_force (hA : 0<p.A) (ht : 0<p.θ) (ha : 0≤p.α) (h : p.α≤p.A*(p.β-p.θ))
    {y : ℝ} (hy : 0<y) : Positive.correction p.flipped y<0 := by
  obtain ⟨ha',hb'⟩ := p.flipped_residues hA
  unfold Positive.correction
  rw [ha',hb']
  change -p.θ*(y-1/p.A)*(1+y)+(-p.α/p.A)*(y-1/p.A)+(-p.β/p.A)*(1+y)<0
  have hd : (p.A:ℝ)≠0 := hA.ne'
  have hid : p.A^2*(-p.θ*(y-1/p.A)*(1+y)+(-p.α/p.A)*(y-1/p.A)+(-p.β/p.A)*(1+y))=
      -p.A^2*p.θ*y*(1+y)-(p.A*(p.β-p.θ)-p.α)*(1+y)-p.α*(1+p.A)*y := by field_simp;ring
  apply neg_of_mul_neg_right (a:=p.A^2) _ (sq_nonneg _)
  rw [hid]
  have h₁ : 0<p.A^2*p.θ*y*(1+y) := by positivity
  have h₂ := mul_nonneg (sub_nonneg.mpr h) (show 0≤1+y by linarith)
  have h₃ : 0≤p.α*(1+p.A)*y := by positivity
  linarith only [h₁,h₂,h₃]

theorem no_second_match (hA : 0<p.A) (hq : 0<p.q) (hk : p.q<1)
    (ht : 0<p.θ) (ha : 0≤p.α) (h : p.α≤p.A*(p.β-p.θ)) : ¬matched p.flipped := by
  intro hm
  obtain ⟨s,r,_,hr,_,he⟩ := ChamberInputs.corrected_pair (p:=p.flipped)
    (one_div_pos.mpr hA) hq (sub_pos.mpr hk) ht.ne' hm
  have hc := mirror_force hA ht ha h hr
  rw [he,sub_self,mul_zero] at hc
  exact lt_irrefl _ hc

theorem four_second (hp : p.saddleRange) (hc : p.field.cycles.encard=4) : matched p.flipped := by
  obtain ⟨a,b,hn,he,_⟩ := (theorem_1_1 p.field).2.2 hc
  have hf : Binest.Twins (model p) := by
    change ∃ a b, a∈(field (model p)).marks ∧ b∈(field (model p)).marks ∧ a≠b
    rw [model_field,he]
    exact ⟨a,b,by simp,by simp,hn⟩
  have hr : Chart.Rect (model p) := by simp [Chart.Rect,model]
  obtain ⟨_,z,_,hz,_,hy⟩ := Binest.output hf hr
  change z∈(field (model p)).marks at hz
  rw [model_field] at hz
  have ht := (p.flipConjugacy hp.1.ne').mark hz
  have hv : 0<(p.flipPoint z).2 := div_pos (neg_pos.mpr hy) hp.1
  exact (regular_nest (p.flipped_range hp) hv).matched ht

theorem model_positive (hp : p.field.positiveDefinite) : 0<p.q ∧ p.C<0 := by
  rw [←model_field] at hp
  have h := (positive_definite _).mpr hp
  have hk := Binary.definite_iff.mp h 1 0 (.inl one_ne_zero)
  have hc := Binary.definite_iff.mp h 0 1 (.inr one_ne_zero)
  simp [Binary.halfJac,model] at hk hc
  exact ⟨hk,hc⟩

theorem SinkSide.no_four (h : SinkSide p) : p.field.cycles.encard≠4 := by
  intro hc
  have hm : p.field.positiveDefinite := by
    by_contra hh
    have hv := corollary_1_2 p.field hh
    rw [hc] at hv
    norm_num at hv
  obtain ⟨hq,hC⟩ := model_positive hm
  have hflip := four_second h.mode.range hc
  rcases h with h|h|h
  · exact h.right.not_gt hq
  · exact hC.not_gt h.1.2.1
  exact no_second_match h.range.1 hq (by linarith [h.range.2.1.2.1])
    h.range.2.1.2.2.2 h.shift.le h.top.le hflip

theorem negative_total (hj : JoinedIn U x.val (-(model p))) :
    p.field.cycles.encard=(field x).cycles.encard := by
  have h := congrArg Prod.fst (sizes_neg (model p) 0)
  change (field (model p)).cycles.encard=(field (-(model p))).cycles.encard at h
  rw [model_field] at h
  have hn := mk_eq_of_joined hj.symm.joined_subtype
  have hr := Bautin.same_count hn
  exact h.trans hr

theorem reflected_total (hj : JoinedIn U x.val (reflect (model p))) :
    p.field.cycles.encard=(field x).cycles.encard := by
  have h := congrArg Prod.fst (sizes_reflect (model p) 0)
  change (field (model p)).cycles.encard=(field (reflect (model p))).cycles.encard at h
  rw [model_field] at h
  have hn := mk_eq_of_joined hj.symm.joined_subtype
  have hr := Bautin.same_count hn
  exact h.trans hr

theorem four_frame (hz : (x.val,m)∈Lane) (ha : angularTag x.val=3) (hn : (field x).cycles.encard=4) :
    ∃ (p : Params) (a : Plane), Nonempty (Stack p a) ∧ LargerSide p ∧ 0≤p.β ∧
      p.field.cycles.encard=4 ∧ JoinedIn U x.val (reflect (model p)) := by
  obtain ⟨p,a,hs,hp|hp⟩ := three_frame hz ha
  · exact ⟨p,a,hs,hp.1,hp.2.1,(reflected_total hp.2.2).trans hn,hp.2.2⟩
  exact (hp.1.no_four ((negative_total hp.2.2).trans hn)).elim

end Chambers.Ascend
