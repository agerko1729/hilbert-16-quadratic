import AscendWideLast261
import AscendSheet261

/-! Source signatures, calibrated motion and zero-trace
coordinates in the mixed chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles One.Stable Confinement
open Bautin (model)
variable {p : Params} {m : Plane} {L R x : ℝ}

theorem Y_wide_first {b : FourCycles.Positive.Profile} (h : FullBox p b) : 0<(Y p).2.1 := by
  change 0< -(p.k*p.A-1-p.q)/(1+p.A)
  have ha := h.basic.1
  exact div_pos (by unfold Params.k; linarith only [h.right_bound]) (by linarith)

theorem Y_wide_second {b : FourCycles.Positive.Profile} (h : FullBox p b) (w : LargerSide p)
    (he : p.e≤3*p.C) : 0<(Y p).2.2.1 := by
  have hv := mul_lt_mul_of_neg_left (show 1+p.A<3 by linarith [h.radius]) w.down
  have ht : p.e/(1+p.A)<p.C := (div_lt_iff₀ (by linarith [w.pos])).mpr (by linarith only [he,hv])
  have hu : p.C≤(1-2*p.q)*p.C := by nlinarith only [mul_neg_of_pos_of_neg w.left w.down]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr (ht.trans_le hu))
    (div_nonneg (mul_nonneg (le_max_right _ _) h.weak) (sq_nonneg _))

theorem wide_vertex (h : LargerSide p) {m : Plane} (he : p.field.eval m=0) (hy : 0<m.2)
    (ht : p.field.trace m=0) : m=vertex p ∧ p.α=0 := by
  obtain ⟨_,hx,hr,_,he'⟩ := axis_zero h he
  rw [he',Params.h,div_eq_zero_iff] at ht
  have hu : m.2=p.A := sub_eq_zero.mp ((mul_eq_zero.mp (ht.resolve_right hy.ne')).resolve_right (by linarith))
  rw [hu] at hr hx
  refine ⟨Prod.ext ?_ hu,by simp [Params.α,hr]⟩
  rw [hx,p.xNull_eq]
  change _= -p.t
  field_simp [h.pos.ne']

theorem wide_alpha (h : LargerSide p) : p.α<0 ↔ 0<height p (base p) := by
  rw [Params.α,height_eq h.hp,div_lt_iff₀ (add_pos zero_lt_one h.pos),zero_mul,neg_lt_zero]

theorem wide_pulse (h : LargerSide p) (he : p.field.eval m=0) (hy : 0<m.2)
    (hm : 0<height p (base p)) (hx : x∈Ioo L R)
    (hr : ∀ r∈Icc L R, Confinement.HasRay p.field m r)
    (h₁ : Confinement.delta p.field m L<0) (h₂ : 0<Confinement.delta p.field m x)
    (h₃ : Confinement.delta p.field m R<0) : Nonempty (Stack p m) := by
  have ha := (wide_alpha h).mpr hm
  have ht : p.field.trace m≠0 := fun hh => ha.ne (wide_vertex h he hy hh).2
  apply pulse he hy _ hx hr h₁ h₂ h₃
  obtain ⟨u,hu,hu',_⟩ := find_cross true (f:=Confinement.delta p.field m) hx.1
    (fun r h => ((hr r ⟨h.1,h.2.trans hx.2.le⟩).regular he).1.sub analyticAt_id) ⟨h₁.le,h₂.le⟩
  have H : Cross p m u := ⟨he,hy,hr _ ⟨hu.1,hu.2.trans hx.2.le⟩,sub_eq_zero.mp hu'⟩
  have hn := strong_orbit H.periodic he (horiz p) ht H.surrounds
  rcases Params.sign_of_upper_mark h.hp hy ⟨_,hn⟩ with hu|hu|hu
  · exact (ha.not_ge hu.2.le).elim
  · exact (ht hu.1).elim
  exact hu.1

theorem Stack.larger_outside (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β) (hr : s.r<R)
    (hh : ∀ r∈Icc s.r R, HasRay p.field m r) : Confinement.delta p.field m R<0 := by
  by_contra! hn
  have h₀ : Confinement.delta p.field m s.r=0 := sub_eq_zero.mpr s.high.fix
  have ha : ∀ r∈Icc s.r R, AnalyticAt ℝ (Confinement.delta p.field m) r := fun r hz =>
    ((hh r hz).regular s.low.zero).1.sub analyticAt_id
  obtain ⟨y,hy,hz,hd⟩ := find_cross true hr ha ⟨h₀.le,hn⟩
  rcases s.all ⟨hh y hy,hz⟩ with hv|hv|rfl
  · linarith [hy.1,s.lc,s.cr]
  · linarith [hy.1,s.cr]
  exact (s.larger_slopes w hb).2.2.not_ge hd

theorem Stack.larger_fired (s : Stack p m) (h : LargerSide p) (hu : model p∈U) :
    (model p,m)∈Ascend.fired := by
  have ht : 0<tr (model p) m := (trace _ _).symm ▸ (s.larger_source h).1
  refine ⟨⟨(evalu _ _).symm.trans s.low.zero,mul_pos ht zero_lt_one⟩,hu,?_⟩
  simp only [Affine.sizes,model_field]
  exact s.count

theorem FullBox.ceiling_strength {B : FourCycles.Positive.Profile} (h : FullBox p B) (hp : LargerSide p) :
    Focused.strength p≤5 := by
  have hq := hp.left
  have h₁ : 0<1+2*p.q := by positivity
  have hv : FourCycles.One.largeRadius p=(4-2*p.q)/(1+2*p.q) := by
    change 2*(1+2*((1-p.q)/p.q))/(3+(1-p.q)/p.q)=_
    rw [show 3+(1-p.q)/p.q=(1+2*p.q)/p.q by field_simp;ring]
    field_simp
    ring
  rcases h.either with h'|hl
  swap
  · unfold Focused.strength
    have he := hl.2.1.trans_lt h.low_one
    nlinarith only [he,hl.1,mul_pos h₁ (sub_pos.mpr he)]
  have ha := h'.radius
  rw [hv,le_div_iff₀ h₁] at ha
  unfold Focused.strength
  linarith only [ha]

end Chambers.Ascend
