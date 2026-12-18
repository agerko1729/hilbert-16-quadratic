import SctCutSafe261
import SctCutBound261
import DivisorAdjust261

/-! After dividing by the squared radius the mean
    divergence separates uniformly from zero on
    rays, even at zero length. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
open Dulac (V)
variable (e : ℝ) (w : Plane) (δ : ℝ)

def u (P : Base) (q : Plane) := max δ (V (v P e w) q)
def test (P : Base) (q p : Plane) := cut e (V w q)*R P (v P e w) p/(u e w δ P q)^2 -
      e*cut (e-1) (V w q)*R P w p/u e w δ P q
def avg (z : Base×(Plane×Plane)) := ∫ s in (0:ℝ)..1,s^3*test e w δ z.1 (s • z.2.1) z.2.2

variable {e w δ} {P : Base} {p q : Plane} {K : Set Plane}

theorem test_cont (he : 1<e) (hd : 0<δ) : Continuous (fun z : Base×(Plane×Plane)=>test e w δ z.1 z.2.1 z.2.2) := by
  have hv : Continuous (fun z : Base×(Plane×Plane)=>v z.1 e w) := contv.comp continuous_fst
  have hV : Continuous (fun z : Base×(Plane×Plane)=>V w z.2.1) := (smoothV w).continuous.comp continuous_snd.fst
  have hu : Continuous (fun z : Base×(Plane×Plane)=>u e w δ z.1 z.2.1) :=
    continuous_const.max (contV.comp (hv.prodMk continuous_snd.fst))
  have hz (z : Base×(Plane×Plane)) : u e w δ z.1 z.2.1 ≠ 0 := (hd.trans_le (le_max_left _ _)).ne'
  have hj : Continuous (fun z : Base×(Plane×Plane)=>R z.1 (v z.1 e w) z.2.2) :=
    contR.comp ((continuous_fst.prodMk hv).prodMk continuous_snd.snd)
  have hk : Continuous (fun z : Base×(Plane×Plane)=>R z.1 w z.2.2) :=
    contR.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd.snd)
  exact ((((cut_cont (zero_lt_one.trans he).le).comp hV).mul hj).div (hu.pow 2) (fun z=>pow_ne_zero _ (hz z))).sub
    (((continuous_const.mul ((cut_cont (sub_nonneg.mpr he.le)).comp hV)).mul hk).div hu hz)

theorem avg_cont (he : 1<e) (hd : 0<δ) : Continuous (avg e w δ) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hh : Continuous (fun z : (Base×(Plane×Plane))×ℝ => (z.1.1,z.2 • z.1.2.1,z.1.2.2)) := by fun_prop
  have ht := (test_cont (w:=w) he hd).comp hh
  exact (continuous_snd.pow 3).mul ht

theorem Cert.test (h : Cert P e w) (hd : 0<δ) (hp : p≠0) (q : Plane) :
    0≤test e w δ P q p ∧ (0<V w q → 0<test e w δ P q p) := by
  have hz : 0<u e w δ P q := hd.trans_le (le_max_left ..)
  have ht := h.2.1 p hp
  have hc (a : ℝ) : 0≤cut a (V w q) := Real.rpow_nonneg (le_max_right _ _) _
  have hn := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (zero_lt_one.trans h.1).le (hc (e-1))) (h.2.2 p)) hz.le
  constructor
  · exact sub_nonneg.mpr (hn.trans (div_nonneg (mul_nonneg (hc _) ht.le) (sq_nonneg _)))
  intro hh
  have he : 0<cut e (V w q) := Real.rpow_pos_of_pos (hh.trans_le (le_max_left ..)) _
  exact sub_pos.mpr (hn.trans_lt (div_pos (mul_pos he ht) (pow_pos hz 2)))

theorem Cert.avg (h : Cert P e w) (hd : 0<δ) (hp : p≠0) (q : Plane) : 0<avg e w δ (P,q,p) := by
  have hy : Continuous (fun s : ℝ=>(P, s • q,p)) := by fun_prop
  have ht := (test_cont (w:=w) h.1 hd).comp hy
  have hc : Continuous (fun s : ℝ=>s^3*Cut.test e w δ P (s • q) p) :=
    (continuous_id.pow 3).mul ht
  apply intervalIntegral.integral_pos zero_lt_one hc.continuousOn
  · intro s hs;exact mul_nonneg (pow_nonneg hs.1.le _) (h.test hd hp _).1
  have hv : Continuous (fun s : ℝ=>V w (s • q)) := (smoothV w).continuous.comp (continuous_id.smul continuous_const)
  have hk : 0<V w ((0:ℝ) • q) := by simp [V,Angle.along]
  obtain ⟨s,hs,hh⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 1 from Ioo_mem_nhdsGT zero_lt_one).and
    ((hv.continuousAt.eventually_const_lt hk).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,Ioo_subset_Icc_self hs,mul_pos (pow_pos hs.1 _) ((h.test hd hp _).2 hh)⟩

theorem avg_eq (he : 1<e) (hd : 0<δ) (hp : ‖q‖ • p=q) (h : ∀ s∈Icc (0:ℝ) 1,δ≤V (v P e w) (s • q)) :
    Flux.mean (force P e w) 0 q=‖q‖^2*avg e w δ (P,q,p) := by
  unfold Flux.mean avg;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  have hv:=h s hs
  have hr (t) : R P t (s • q)=(s*‖q‖)^2*R P t p := by
    rw [←homogeneous,←smul_smul,hp]
  simp only [Flux.ray,zero_add,divergence he (hd.trans_le hv).ne',test,u,max_eq_right hv,hr]
  ring

theorem Cert.clean (h : Cert P e w) : ∀ᶠ T in 𝓝 P,∀ Q : Base,Q.1=T.1 → Q.Loose → Hopf.Clean Q.W 0 := by
  obtain ⟨δ,hd,hs⟩:=h.margin
  have he : ∀ᶠ Q in 𝓝 P,∀ u∈Metric.closedBall (0:Plane) 1 ×ˢ Metric.sphere (0:Plane) 1,
      0<Cut.avg e w δ (Q,u) := by
    apply ((isCompact_closedBall ..).prod (isCompact_sphere ..)).eventually_forall_of_forall_eventually
    intro u hu;exact (isOpen_lt continuous_const (avg_cont h.1 hd)).eventually_mem (h.avg hd (sphere_ne hu.2) u.1)
  filter_upwards [he,hs] with T ha hb Q heq hq
  obtain ⟨u,z⟩:=T;obtain ⟨t,x⟩:=Q;change t=u at heq;subst t
  let Q : Base:=(u,x)
  change Q.Loose at hq
  change ∀ t∈Metric.closedBall (0:Plane) 1 ×ˢ Metric.sphere (0:Plane) 1,0<Cut.avg e w δ (Q,t) at ha
  change ∀ K,Guard Q.W K → ∀ p∈closure (inner K),δ≤V (v Q e w) p at hb
  apply hq.clean
  intro K hk
  let F:=force Q e w
  have ht {p} (hp : p∈rim K) : ∀ s∈Icc (0:ℝ) 1,δ≤V (v Q e w) (s • p) := by
    intro s hs
    apply hb K hk
    rcases hs.2.lt_or_eq with hs'|rfl
    · exact subset_closure (hk.contract (Guard.rim_closure hp) ⟨hs.1,hs'⟩)
    simpa using Guard.rim_closure hp
  have hf {p} (hp : p∈rim K) : Flux.smooth F 0 p := by
    intro s hs;rw [Flux.ray,zero_add];exact smooth h.1 (hd.trans_le (ht hp s hs)).ne'
  have hh : (zeros Q.W).Finite := by
    apply ((finite_singleton ((1,0):Plane)).insert 0).subset
    intro p hp;exact (eq_or_ne p 0).imp_right (fun hn=>hq.gap.solve hn hp)
  apply hk.no_rise hh (Flux.flux F 0) (fun _ hp=>(hf hp).cont)
  intro z t k hk' hp hv hz
  have hp' := hk.nonzero hp.1
  have hpar : Affine.wedge (k • vel Q.W (z t)) (F (z t))=0 := by simp [F,force,Affine.wedge];ring
  have hh:=Flux.rate (m:=0) hz (by rw [sub_zero]; exact hf hp) hpar
  simp only [sub_zero] at hh
  change 0<deriv (fun s=>Flux.flux F 0 (z s)) t
  rw [hh.deriv]
  apply mul_pos
  · change 0<Affine.wedge (z t) (k • vel Q.W (z t))
    rw [Wheel.wedge_scale₂];exact mul_pos hk' hv
  obtain ⟨p,hp₁,hp₂⟩:=repr hp'
  change 0<Flux.mean (force Q e w) 0 (z t)
  rw [avg_eq h.1 hd hp₂ (ht hp)]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp')) (ha (z t,p)
    ⟨by simpa using bounded hq hk hp,hp₁⟩)
end Chambers.Sct.Cut