import SecClean261
import TestedGerm261

/-! A simple trick for the tangencies of the secant motion.
Perturb the earlier weak field by a small clockwise quarter
turn of the later field. This is on the regular source side
of the earlier point, and the comparison is now strictly
inward everywhere except at the common zeros. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Elliptic
open Chambers.Affine Wheel
variable {f g k : Coeff} {t : ℝ}

def Trap (g : Coeff) := ∃ f K, Guard f K ∧ Enters g f K ∧ RadialPull g K

theorem Weak.traced (h : Weak g) (hc : ¬circuit g) (ht : Trap g) : Traced g := by
  obtain ⟨f,K,hf,he,hp⟩ := ht
  have hr := h.rotor
  have hl := leading_of_good_infinity h.inf
  have hm : ∀ᶠ k in 𝓝 g, k ∈ Hopf.plus → ∃ G, (field k).PeriodicOrbit G ∧ FourCycles.Surrounds G 0 := by
    filter_upwards [he.near hf,hp.near hf hr,hr.near,nearby hl h.sole.simple h.sole.2.1] with k he hp hr hh hk
    obtain ⟨G,hG,_,ha⟩ := hf.pull_orbit (hr hk.1) he (hp hk.1) hk.2 hh.2 hh.1
    exact ⟨G,hG,ha⟩
  have ht : Continuous (fun g => tr g 0) := by unfold tr;fun_prop
  filter_upwards [eventually_eventually_nhds.mpr hm,h.sole.near hl,good_infinity_persists h.inf,
    Limit.simple_no_circuit h.sole.simple h.inf hc,Zeros.leading_persists hl,Hopf.angular_persists h.inf]
      with k hh hs hi hc hl ha hk
  have hs' := hs hk.1
  refine ⟨(show Source k 0 from ⟨hk.1,hs'.2.1,hk.2,hs'.2.2⟩).goodFinite,hi,hl.2.trans h.nodal,
    ha.trans h.unique,hc,fun hu => hu.regular hs' hk.2.ne' hi hc ?_⟩
  filter_upwards [hh,ht.continuousAt.eventually_const_lt hk.2] with y hy ht hz
  exact hy ⟨hz,ht⟩

theorem one_at (h : JoinedIn U f g) (hs : Sole g) (ho : (field f).cycles.encard=1) : (sizes g 0).2=1 := by
  have he := mk_eq_of_joined h.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits g).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral h.source_mem),sphere_count_eq (nonneutral h.target_mem),ho] at ht
  have he : (field g).cycles=(field g).nest 0 := by
    ext G;exact ⟨fun h => ⟨h,(field_eval _ _).trans hs.1,hs.surrounds _ h.1⟩,fun h => h.1⟩
  rw [he] at ht;exact ht.symm

def clockwise : Matrix2 := ((0,-1),(1,0))

theorem strict (h : Advance g k) (ht : 0<t) : Turns (Wheel.mix g (leftPair k clockwise) t) k := by
  intro p
  rw [mix_vel,SaddleForm.vel_left]
  by_cases he : vel k p=0
  · exact .inl ⟨by simp [he,h.zero _ he,act_zero],he⟩
  right
  rw [show wedge (vel g p+t • act clockwise (vel k p)) (vel k p)=
    wedge (vel g p) (vel k p)+t*Affine.sq (vel k p) by simp [wedge,clockwise,act,Affine.sq];ring]
  exact add_pos_of_nonneg_of_pos (h.wedge _) (mul_pos ht (sq_pos he))

theorem advance_seal (hg : Weak g) (hk : Weak k)
    (hf : Hopf.approaches f g) (ho : (field f).cycles.encard=1) (h : Advance g k) :
    Trap k ∧ ¬circuit k := by
  let q := leftPair k clockwise
  let L := Wheel.mix g q
  have hv : Tendsto L (𝓝[>] (0:ℝ)) (𝓝 g) := by
    simpa [L,mix_zero] using ((mix_cont g q).tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  obtain ⟨t,ht,ha,hs,hr⟩ := (eventually_mem_nhdsWithin.and
    (hv.eventually (hf.and ((hg.sole.near (leading_of_good_infinity hg.inf)).and hg.rotor.near)))).exists
  have hz : vel (L t) 0=0 := by simp [L,q,mix_vel,SaddleForm.vel_left,act_zero,hg.sole.1,hk.sole.1]
  have he : tr (L t) 0>0 := by
    have h₁ : tr (L t) 0=tr g 0+t*tr q 0 := by simp [L,Wheel.mix,tr];ring
    have h₂ : tr q 0=initial k (1,0)+initial k (0,1) := by
      rw [←trace_jac,show q=leftPair k clockwise from rfl,jac_left]
      simp [compose,trace,clockwise,act,initial,wedge]
    rw [h₁,h₂,hg.trace,zero_add]
    exact mul_pos ht (add_pos (hk.rotor.rot _ (by simp)) (hk.rotor.rot _ (by simp)))
  have hj := ha ⟨hz,he⟩
  have h₁ := one_at hj (hs hz) ho
  have hv : Turns (L t) k := strict h ht
  obtain ⟨K,hK,_,hs'⟩ := occupied_iff.mpr (h₁.trans_ne one_ne_zero)
  have hG := periodic_guard (hr hz) (hs hz).2.1 hK.1 hs'
  have hm := RegularRim.of_orbit hK.1
  refine ⟨⟨_,K,hG,hv.enters hm,hv.pull hG hm⟩,fun hc => ?_⟩
  obtain ⟨K,hK,hsep⟩ := hk.sole.network hk.rotor hk.inf (by rw [hk.nodal];norm_num) hc
  exact hv.no_network (hr hz) hj.target_mem he h₁ hK hsep

end Chambers.Node.Elliptic

namespace Chambers.SecWeak
open Node.Elliptic
variable {a b h d c : ℝ} {f : Coeff}

theorem forward (hg : Gap a b h) (hc : d≤c) (hδ : ∀ t∈Icc d c, delta (S a b h t)<0)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1) :
    Related f (S a b h c) := by
  have hd := hg.weak (hδ _ ⟨le_rfl,hc⟩)
  have he : ∀ g ∈ (S a b h) '' Icc d c, vel g 0=0 ∧ tr g 0=0 ∧ ¬badInfinity g ∧ Traced g := by
    rintro _ ⟨t,ht,rfl⟩
    have hu := hg.weak (hδ t ht)
    obtain ⟨h₁,h₂⟩ := advance_seal hd hu hf ho (hg.turn ht.1)
    exact ⟨hu.sole.1,hu.trace,hu.inf,hu.traced h₂ h₁⟩
  have hs : Continuous (S a b h) := continuousS continuous_const continuous_const continuous_const continuous_id
  have hw := (isPreconnected_Icc (a:=d) (b:=c)).image _ hs.continuousOn
  exact (related_of hf).wall hw he (mem_image_of_mem _ ⟨le_rfl,hc⟩) (mem_image_of_mem _ ⟨hc,le_rfl⟩)

theorem step (hg : Gap a b h) (hc : d≤c) (hδ : ∀ t∈Icc d c, delta (S a b h t)<0)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1)
    (hd : 0<c) (he : 0<ell a b h c) : Hopf.approaches f base := by
  have hm : Matched a b h c := ⟨hg,hδ _ ⟨hc,le_rfl⟩,hd,he⟩
  exact hm.reaches.mp ((forward hg hc hδ hf ho).approaches hm.available)

end Chambers.SecWeak
