import SecEnter261

/-! A homogeneous change of angle on a radial disk.
Strict comparison persists on its transported boundary. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Wheel
open Chambers.Affine

structure AngleMap where
  R : Plane → Plane
  I : Plane → Plane
  RI : ∀ p, R (I p)=p
  IR : ∀ p, I (R p)=p
  contR : Continuous R
  contI : Continuous I
  scale : ∀ (s : ℝ) p, R (s • p)=s • R p
  smooth : ∀ p, p≠0 → ContDiffAt ℝ 1 R p
  linear : ∀ p, p≠0 → fderiv ℝ R p p=R p

namespace AngleMap
variable (L : AngleMap) {f g : Coeff} {K : Set Plane} {p : Plane}

theorem R0 : L.R 0=0 := by simpa using L.scale 0 0
theorem I0 : L.I 0=0 := by exact (congrArg L.I L.R0).symm.trans (L.IR 0)
theorem Rne (hn : p≠0) : L.R p≠0 := by intro he;apply hn;rw [←L.IR p,he,L.I0]
theorem Ine (hn : p≠0) : L.I p≠0 := by intro he;apply hn;rw [←L.RI p,he,L.R0]
theorem inv_scale (s : ℝ) (p : Plane) : L.I (s • p)=s • L.I p := by
  rw [←L.IR (s • L.I p),L.scale,L.RI]

def disk (K : Set Plane) := L.R ⁻¹' closure (inner K)
def boundary (K : Set Plane) := L.R ⁻¹' rim K
def enters (f g : Coeff) (K : Set Plane) := ∀ p∈L.boundary K,
  0<wedge (vel f (L.R p)) (fderiv ℝ L.R p (vel g p))
def pulls (g : Coeff) (K : Set Plane) := ∀ p∈L.disk K, p≠0 → ∀ s : ℝ, vel g p=s • p → s<0

theorem compact {B : Set Plane} (h : IsCompact B) : IsCompact (L.R ⁻¹' B) := by
  have he : L.R ⁻¹' B = L.I '' B := by
    ext p;constructor
    · exact fun hp => ⟨L.R p,hp,L.IR p⟩
    rintro ⟨q,hq,rfl⟩
    change L.R (L.I q)∈B
    rwa [L.RI]
  rw [he];exact h.image L.contI

theorem boundary_ne (h : Guard f K) (hp : p∈L.boundary K) : p≠0 :=
  fun he => h.nonzero hp.1 ((congrArg L.R he).trans L.R0)

theorem strict (h : Guard f K) (hr : RegularRim f K)
    (hw : ∀ p, p≠0 → vel f (L.R p)≠0 → 0<wedge (vel f (L.R p)) (fderiv ℝ L.R p (vel g p))) :
    L.enters f g K ∧ L.pulls g K := by
  refine ⟨fun p hp => hw _ (L.boundary_ne h hp) (hr _ hp),?_⟩
  intro p hp hn r he
  have hs := hr.strict h hp (L.Rne hn)
  have ht := hw _ hn (spin_move hs)
  rw [he,map_smul,L.linear _ hn,wedge_scale₂,wedge_flip] at ht
  exact neg_of_mul_pos_left ht (neg_nonpos.mpr hs.le)

variable {L}
theorem enters.near (he : L.enters f g K) (h : Guard f K) : ∀ᶠ G in 𝓝 g, L.enters f G K := by
  apply (L.compact h.compact_rim).eventually_forall_of_forall_eventually
  intro p hp
  have ht := (L.smooth p (L.boundary_ne h hp)).continuousAt_fderiv one_ne_zero
  have hv : Continuous (fun v : Coeff × Plane => vel v.1 v.2) := by unfold vel hom;fun_prop
  have h₁ : ContinuousAt (fun v : Coeff × Plane => vel f (L.R v.2)) (g,p) := by
    have hR := L.contR;unfold vel hom;fun_prop
  have h₂ : ContinuousAt (fun v : Coeff × Plane => fderiv ℝ L.R v.2 (vel v.1 v.2)) (g,p) :=
    (ht.comp (x:=(g,p)) continuousAt_snd).clm_apply hv.continuousAt
  exact ((h₁.fst.mul h₂.snd).sub (h₁.snd.mul h₂.fst)).eventually_const_lt (he _ hp)

theorem enters.run (he : L.enters f g K) (h : Guard f K) {z : ℝ → Space} (hz : Trajectory g z)
    (hw : 0 < (z 0).2) (ha : L.R (affine (z 0))∈inner K) {t : ℝ} (ht : 0≤t) :
    L.R (affine (z t))∈inner K := by
  apply no_exit (inner_open h.finiteSize.isClosed) (L.contR.comp (affine_cont hz hw)) _ ha ht
  intro u hc hn
  have hp := (h.closure_cases hc).resolve_left hn
  have hw := hz.height_pos hw u
  have hd := ((L.smooth _ (L.boundary_ne h hp)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u
    (hz.affine_rate hw.ne')
  apply h.curve_enter hd hp
  rw [map_smul,wedge_scale₂]
  exact mul_pos hw (he _ hp)

theorem pulls.sole (hp : L.pulls g K) (hh : p ∈ L.disk K) (hv : vel g p=0) : p=0 := by
  by_contra hn; exact lt_irrefl _ (hp _ hh hn 0 (by simp [hv]))

end AngleMap
end Chambers.Wheel
