import CrowdCode261

/-! A turning criterion on a compact limit set. A point with
nonpositive angular velocity and smallest height is impossible
if the vertical velocity is nonzero there and all such points
are below the equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine Wheel Limit Lift
variable {f : Coeff} {S : Set Plane} {z : ℝ → Space}

theorem less_right {v : ℝ→ℝ} (hd : deriv v 0<0) : ∀ᶠ t in 𝓝[>] (0:ℝ),v t<v 0 := by
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t=>v 0-v t)
    (by rw [deriv_const_sub];exact neg_pos.mpr hd) (sub_self _)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  exact sub_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hp))))
theorem less_left {v : ℝ→ℝ} (hd : 0<deriv v 0) : ∀ᶠ t in 𝓝[<] (0:ℝ),v t<v 0 := by
  have hh := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t=>v t-v 0)
    (by rw [deriv_sub_const];exact hd) (sub_self _)
  filter_upwards [hh.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hp
  exact sub_neg.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hp))))

theorem shadow_spin (hf : Rotor f) (hc : IsCompact S) (hu : ∀p∈S,localArc f S p)
    (h : ∀p∈S,spin f p≤0 → p.2<0 ∧ (vel f p).2≠0) : ∀p∈S,0<spin f p := by
  intro p hp
  by_contra! hh
  let E := S ∩ {v | spin f v≤0}
  have hE : IsCompact E := hc.inter_right (isClosed_le (spin_cont f) continuous_const)
  obtain ⟨v,hv,hmin⟩ := hE.exists_isMinOn ⟨p,hp,hh⟩ continuous_snd.continuousOn
  obtain ⟨x,hx,hw,rfl,ht⟩ := hu v hv.1
  let c := affine ∘ x
  let r := fun t => spin f (c t)
  let y := fun t => (c t).2
  obtain ⟨hy,hm⟩ := h _ hv.1 hv.2
  have hn : c 0≠0 := fun hk=>hy.ne (congrArg Prod.snd hk)
  have hd₀ : HasDerivAt y ((x 0).2*(vel f (c 0)).2) 0 := (hx.affine_rate hw.ne').snd
  have hd := hd₀.deriv
  have hdy : deriv y 0≠0 := hd.trans_ne (mul_ne_zero hw.ne' hm)
  have hlow (u : ℝ) (he : r u≤0) : y 0≤y u := hmin ⟨ht u,he⟩
  rcases (show r 0≤0 from hv.2).lt_or_eq with hl|hl
  · have hcont : ContinuousAt r 0 := (spin_cont f).continuousAt.comp (hx.affine_rate hw.ne').continuousAt
    have hl' : IsLocalMin y 0 := (hcont.eventually_mem (Iio_mem_nhds hl)).mono fun t ht => hlow _ ht.le
    exact hdy hl'.deriv_eq_zero
  obtain ⟨a,ha⟩ := Equator.proportional hn hl
  have hd' : deriv r 0= -((x 0).2*a*initial f (c 0)) := (spin_d hf hx hw hl ha).deriv
  rw [ha] at hd
  change deriv y 0=(x 0).2*(a*(c 0).2) at hd
  rw [←mul_assoc] at hd
  rcases lt_or_gt_of_ne hdy with hneg|hpos
  · have h₁ := pos_of_mul_neg_left (hd ▸ hneg) hy.le
    have h₂ := hd'.trans_lt (neg_neg_of_pos (mul_pos h₁ (hf.rot _ hn)))
    obtain ⟨u,hu,hv⟩ := ((less_right hneg).and (less_right h₂)).exists
    exact hu.not_ge (hlow u (hv.trans_eq hl).le)
  have h₁ := neg_of_mul_pos_left (hd ▸ hpos) hy.le
  have h₂ := hd'.symm ▸ neg_pos.mpr (mul_neg_of_neg_of_pos h₁ (hf.rot _ hn))
  obtain ⟨u,hu,hv⟩ := ((less_left hpos).and (less_left h₂)).exists
  exact hu.not_ge (hlow u (hv.trans_eq hl).le)

theorem compact_forces (hf : Rotor f) (hfin : (zeros f).Finite)
    (hd : 0<det f 0) (hp : 0<tr f 0) (hs : IsCompact S)
    (h : ∀p∈S,p≠0 → spin f p≤0 → p.2<0 ∧ (vel f p).2≠0)
    (hz : Trajectory f z) (hw : 0<(z 0).2) (ha : ∀ᶠ t in atTop,affine (z t)∈S) :
    ∃G,(field f).PeriodicOrbit G ∧ G⊆S := by
  obtain ⟨d,hd',he⟩ := energy_floor ⟨hf.base,hd,hp⟩ hz hw
  have hc : Continuous (Collar.energy f 0) := by unfold Collar.energy Collar.metric Collar.dot act;fun_prop
  let U := S ∩ {p | d≤Collar.energy f 0 p}
  have hu : IsCompact U := hs.inter_right (isClosed_le continuous_const hc)
  have ht := omega_box hu hz hw (ha.and ((eventually_ge_atTop 0).mono he))
  have hin : ∀q∈omega z,0<q.2 := by
    intro q hq;obtain ⟨x,_,rfl⟩ := ht hq;exact up_pos x
  have hsu : shadow z ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx,rfl⟩ := ht hq
    simpa using hx
  have ho : (0:Plane)∉shadow z := by
    intro h₀
    have hh := (hsu h₀).2
    simpa [Collar.energy,Collar.metric,Collar.dot,act,hd'.not_ge] using hh
  have hi (p : Plane) (hp : p∈shadow z) := h p (hsu hp).1 (fun e=>ho (e ▸ hp))
  have hmov (p : Plane) (hp : p∈shadow z) : vel f p≠0 := by
    intro he
    exact (hi p hp (by simp [spin,he,wedge])).2 (by rw [he];rfl)
  have hK : IsCompact (shadow z) := by
    have hv : IsCompact (omega z) := disk_compact.of_isClosed_subset isClosed_setOfPred_clusterPt
      (fun _ hp => in_disk hz.solution hp)
    exact hv.image_of_continuousOn (fun p hp => (chart_cont (hin _ hp)).continuousWithinAt)
  have hthrough : ∀p∈shadow z,localArc f (shadow z) p := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨x,hx,he,hs⟩ := travels hz.solution hq
    have hn : compact f (x 0)≠0 := by
      rw [he]
      exact fun he=>hmov _ ⟨q,hq,rfl⟩ (finite_zero (hin q hq).ne' he).2
    exact ⟨x,hx.trajectory hn,hin _ (hs 0),congrArg affine he,fun t=>⟨_,hs t,rfl⟩⟩
  have hv : Winding f z := ⟨hf,hz,hw,hin,ho,fun p hp=>(shadow_spin hf hK hthrough hi p hp).le⟩
  obtain ⟨G,hG,hg⟩ := hv.loop hfin hmov
  exact ⟨G,hG,hg.trans (hsu.trans inter_subset_left)⟩
end Chambers.Fence.Crowd
