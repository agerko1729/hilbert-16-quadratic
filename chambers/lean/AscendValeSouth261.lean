import AscendBasinEqual261
import BautinExchange261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open FourCycles Confinement
open Bautin.Sky
theorem mismatch (ha : 0<p.A) (hq : 0<p.q) (he : p.q<1)
    (hf : ∀ y,0<y → Positive.correction p y<0) : Mismatch p := by
  intro l r hl hu hv ht hw
  have hr := ha.trans hv
  rw [Saddle.height_eq p (by linarith only [hq])] at ht
  have hm : Saddle.F p l=Saddle.F p r := by linarith only [ht]
  rw [Positive.correction_force p hq he ha hl hu.ne,
    Positive.correction_force p hq he ha hr hv.ne',hm,add_right_inj] at hw
  have h₀ := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (Saddle.S_pos p hl) (hf l hl))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hu) (add_pos zero_lt_one hl))
  have h₁ := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Saddle.S_pos p hr) (hf r hr))
    (mul_pos (sub_pos.mpr hv) (add_pos zero_lt_one hr))
  exact (h₁.trans h₀).ne hw.symm

theorem south (ha : 0<p.A) (hq : 0<p.q) (he : p.q<1) (ht : 0<p.θ)
    (hu : 0≤p.α) (hr : p.α≤p.A*(p.β-p.θ)) : Mismatch p.flipped :=
  mismatch (one_div_pos.mpr ha) hq he (fun _ hy => mirror_force ha ht hu hr hy)

theorem west_only (hu : Upper p) (hh : p.saddleRange) (ht : p.θ≠0) (hm : Mismatch p.flipped)
    (hf : Pure (model p)) (N : Network (model p)) : west∈N.knots := by
  have hg := hu.mirror hh hf
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  obtain ⟨M,hM⟩ := Bautin.Sky.mirrored hh hv he
  have hn : west∉M.knots := by
    intro hx
    obtain ⟨w⟩ := hg.flight hx
    exact w.impossible (p.flipped_range hh) ht hm
  rcases lt_trichotomy v.1.2 0 with hl|hl|hl
  · exact (hn (hg.west_of_north hM ⟨by simp [he],neg_pos.mpr hl,M.isSaddle hM⟩)).elim
  · rcases yaxis v (N.isSaddle hv).1 he hl with rfl|rfl
    · exact hv
    exact (hn (by simpa [east,west] using hM)).elim
  exact hu.west_of_north hv ⟨he,hl,N.isSaddle hv⟩

theorem only_up (h : Area p) (hq : 0<p.q) (hc : p.C<0) : Upper p := by
  refine ⟨hq,h.right,h.g_pos,hc,?_⟩
  intro x hx hy
  obtain ⟨he,hd⟩|⟨he,_⟩ := hx.2.2
  swap;exact he
  have hz : p.field.eval (affine x)=0 := (evalu ..).trans (finite_zero he.ne' hx.2.1).2
  have hp : 0<(affine x).2 := lt_of_le_of_ne (div_nonneg hy he.le) (axis_zero h hz).1.symm
  have hb := slope_neg p (h.bounds hq) hp (.inr hc.le)
  rw [←field_det,model_field,(axis_zero h hz).2.2.2.1] at hd
  exact (hd.not_gt (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hb)).elim

end Chambers.Ascend.Basin.Vale
