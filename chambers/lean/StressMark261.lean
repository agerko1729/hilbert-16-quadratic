import StressDerivative261
/-! Openness of the horizontal turning criterion,
including trajectories approaching the origin. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
variable {f : Coeff} {K G : Set Plane} {p : Plane}
def test (g : Coeff) (K : Set Plane) :=
  ∀z∈K,z≠0 → spin g z≤0 → z.1≠0 ∧ (vel g z).1≠0
def readRay (g : Coeff) (p : Plane×ℝ) :=
  0<wedge p.1 (rayRate g p.1 p.2) ∨ (p.1.1≠0 ∧ (rayRate g p.1 p.2).1≠0)
theorem assigned (hf : Rotor f) (h : test f K) {v : Plane} {t : ℝ}
    (hv : v≠0) (ht : 0≤t) (hp : t • v∈K) : readRay f (v,t) := by
  rcases ht.eq_or_lt with rfl|ht
  · left;simpa [rayRate,initial] using hf.rot _ hv
  by_cases he : 0<wedge v (rayRate f v t)
  · exact .inl he
  have hm := velocity_rate hf.base v t
  have hs : spin f (t • v)≤0 := by
    rw [spin,hm,wedge_scale₁,wedge_scale₂]
    exact mul_nonpos_of_nonneg_of_nonpos ht.le (mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp he))
  obtain ⟨hx,hy⟩:=h _ hp (smul_ne_zero ht.ne' hv) hs
  rw [hm] at hy
  exact .inr ⟨right_ne_zero_of_mul hx,right_ne_zero_of_mul hy⟩

theorem readRay.near {p : Plane×ℝ} (h : readRay f p) :
    ∀ᶠ w : Coeff×Plane×ℝ in 𝓝 (f,p),readRay w.1 w.2 := by
  have hc : Continuous (fun w : Coeff×Plane×ℝ => rayRate w.1 w.2.1 w.2.2) := by
    unfold rayRate act jac hom;fun_prop
  have hv : Continuous (fun w : Coeff×Plane×ℝ => w.2.1) := continuous_snd.fst
  rcases h with h|⟨hx,hy⟩
  · have h₁ : Continuous (fun w : Coeff×Plane×ℝ => wedge w.2.1 (rayRate w.1 w.2.1 w.2.2)) :=
      (hv.fst.mul hc.snd).sub (hv.snd.mul hc.fst)
    exact ((h₁.tendsto (f,p)).eventually_const_lt h).mono fun _ h=>.inl h
  filter_upwards [(hv.fst.tendsto (f,p)).eventually_ne hx,(hc.fst.tendsto (f,p)).eventually_ne hy] with w wx wy
  exact .inr ⟨wx,wy⟩

theorem test.near (h : test f K) (hk : IsCompact K) (hf : Rotor f) :
    ∀ᶠ g in 𝓝 f,vel g 0=0 → test g K := by
  obtain ⟨r,hr⟩:=(Metric.isBounded_iff_subset_closedBall (0:Plane)).mp hk.isBounded
  let S:=Metric.sphere (0:Plane) 1 ×ˢ Icc 0 r ∩ {p | p.2 • p.1∈K}
  have hS : IsCompact S := ((isCompact_sphere ..).prod isCompact_Icc).inter_right
    (hk.isClosed.preimage (continuous_snd.smul continuous_fst))
  have he : ∀ᶠ g in 𝓝 f,∀p∈S,readRay g p := by
    apply hS.eventually_forall_of_forall_eventually
    rintro ⟨p,t⟩ ⟨⟨hp,ht⟩,hq⟩
    exact (assigned hf h (by intro he;change p=0 at he;simp [he] at hp) ht.1 hq).near
  filter_upwards [he] with g he hg z hz hn hs
  let p:=‖z‖⁻¹ • z
  have ht:=norm_pos_iff.mpr hn
  have hh : ‖z‖ • p=z := smul_inv_smul₀ ht.ne' z
  have hu := velocity_rate hg p ‖z‖
  have hv : (p,‖z‖)∈S := ⟨⟨(Step.profile_ok hn).1,ht.le,by simpa using hr hz⟩,by simpa [hh]⟩
  obtain hl|hl := he _ hv
  · have hpos : 0<spin g (‖z‖ • p) := by
      rw [spin,hu,wedge_scale₁,wedge_scale₂];exact mul_pos ht (mul_pos ht hl)
    rw [hh] at hpos;exact (hpos.not_ge hs).elim
  have hk' : (‖z‖ • p).1≠0 ∧ (vel g (‖z‖ • p)).1≠0 := by
    rw [hu];exact ⟨mul_ne_zero ht.ne' hl.1,mul_ne_zero ht.ne' hl.2⟩
  rwa [hh] at hk'

theorem reaches_right (h : FourCycles.Surrounds G p) :
    ∃q∈G,p.1≤q.1 ∧ p.2=q.2 := by
  by_contra! hn
  let k:=fun t:ℝ=>(t,p.2)
  have hc : Continuous k := by unfold k;fun_prop
  have he : k '' Ici p.1⊆connectedComponentIn Gᶜ p := by
    apply (isPreconnected_Ici.image _ hc.continuousOn).subset_connectedComponentIn ⟨p.1,le_rfl,rfl⟩
    rintro _ ⟨t,ht,rfl⟩ hv
    exact hn _ hv ht rfl
  obtain ⟨M,hM⟩ := (h.2.isCompact_closure.image continuous_fst).bddAbove
  let t:=max p.1 M+1
  have h₁ : p.1≤t := (le_max_left ..).trans (le_add_of_nonneg_right zero_le_one)
  have h₂ : M<t := (le_max_right ..).trans_lt (lt_add_of_pos_right _ one_pos)
  exact h₂.not_ge (hM (mem_image_of_mem Prod.fst (subset_closure (he (mem_image_of_mem k h₁)))))

def hull (K : Set Plane) (r : ℝ) :=
  Prod.fst '' ((Metric.closedBall (0:Plane) r ×ˢ K) ∩ {p | p.1.1≤p.2.1 ∧ p.1.2=p.2.2})
theorem hull_compact (hk : IsCompact K) (r : ℝ) : IsCompact (hull K r) :=
  (((isCompact_closedBall ..).prod hk).inter_right
    ((isClosed_le continuous_fst.fst continuous_snd.fst).inter
      (isClosed_eq continuous_fst.snd continuous_snd.snd))).image continuous_fst
theorem mark (hk : IsCompact K) (hl : LeadingRegular f) (hr : Rotor f)
    (h : ∀r,test f (hull K r)) : ∀ᶠg in 𝓝 f,vel g 0=0 →
        ∀G,(field g).PeriodicOrbit G → G⊆K → FourCycles.Surrounds G 0 := by
  obtain ⟨r,_,h₁⟩:=Zeros.uniform_bound hl
  filter_upwards [h₁,(h r).near (hull_compact hk r) hr] with g hh he hg G hG hs
  obtain ⟨m,⟨hm,_⟩,hc,_⟩:=FourCycles.periodic_orbit_mark hG
  rw [field_eval] at hm
  obtain ⟨q,hq,hv⟩:=reaches_right hc
  have hm' : m∈hull K r:=⟨(m,q),⟨⟨hh hm,hs hq⟩,hv⟩,rfl⟩
  by_cases hn : m=0
  · exact hn ▸ hc
  exact ((he hg m hm' hn (by simp [spin,hm,wedge])).2 (by rw [hm];rfl)).elim
end Chambers.Fence.Crowd.Stress
