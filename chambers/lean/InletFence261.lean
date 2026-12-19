import InletOpening261
import InletForce261

/-! The passive-saddle estimate is uniform under motion of
    the reciprocal heights as well as the other coefficients. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a:Sheet} {i α δ:ℝ}
def block (a:Sheet) (i α δ:ℝ) (z:Space):=
  z.1.1+(1-a.u)*(a.v-1)*z.2-a.u*a.v*z.1.2+α*(z.2-i*(z.2+z.1.2))-δ*z.2
theorem block_up (a:Sheet) (p:Plane):0≤a.block i α δ (Lift.up p) ↔ δ≤a.gauge i α p:=by
  unfold block
  rw [sub_nonneg]
  exact a.in_band p
theorem Passes {J:Sheet→ℝ} (h:a.Passive t (J a)) (hh:a.Inner) (hv:a.Valid) (hj:Continuous J)
    (hJ:∀ᶠ z:Steps in 𝓝 (a,t),z.1.Passive z.2 (J z.1)):
    ∃α δ:ℝ,0<δ ∧ ∀ᶠ v:Steps in 𝓝 (a,t),v.1.Inner → ∀K,(field (v.1.F v.2)).PeriodicOrbit K →
      FourCycles.Surrounds K 0 → ∀p∈K,δ≤v.1.gauge (J v.1) α p:=by
  obtain ⟨α,ha,he,hg⟩:=h.tune hh hv
  have hn:=left_ne_zero_of_mul ha.ne'
  have hi:=(h.index hh).ne'
  let R:=fun w:Steps×Plane=>w.1.1.σ w.1.2*w.1.1.Rg (J w.1.1) α w.1.2 (w.1.1.restore (J w.1.1) α w.2)
  have cR:ContinuousAt R ((a,t),0):=by
    unfold R Rg eps σ drift restore;fun_prop
  have cr:∀ᶠ z:Steps×Plane in 𝓝 ((a,t),0),R z<0:=
    cR.eventually_lt_const (by dsimp [R];rw [a.start_restore h.either hi hn];exact hg)
  obtain ⟨X,hX,Y,hY,hsub⟩:=mem_nhds_prod_iff.mp cr
  obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp hY
  have cE:Continuous (fun s:Steps=>s.1.σ s.2*s.1.eps (J s.1) α s.2):=by unfold eps σ;fun_prop
  have cS:Continuous (fun s:Steps=>α*s.1.σ s.2):=by unfold σ;fun_prop
  refine ⟨α,δ,hδ,?_⟩
  filter_upwards [hX,(cE.tendsto (a,t)).eventually_const_lt he,(cS.tendsto (a,t)).eventually_const_lt ha,hJ] with b hs he ha h hh K hK hk
  obtain ⟨a,t⟩:=b
  let i:=J a
  change a.Passive t i at h
  change a.Inner at hh
  change 0<α*a.σ t at ha
  change 0<a.σ t*a.eps i α t at he
  change (field (a.F t)).PeriodicOrbit K at hK
  have hi:=(h.index hh).ne'
  have hn':=h.ne
  have hstrip:=hh.strip hK hk
  have hw:=hh.wall hn' hK hk
  obtain ⟨z,hz,hu,⟨T,hT,hper⟩,rfl⟩:=hK
  let L:FourCycles.Loop (field (a.F t)):=⟨z,hz,hu,T,hT,hper⟩
  have cg:Continuous (a.gauge i α):=by unfold gauge wall gap;fun_prop
  obtain ⟨r,hr⟩:=L.compact.exists_isMinOn (range_nonempty L.z) cg.continuousOn
  obtain ⟨⟨u,rfl⟩,hr⟩:=hr
  have hm:IsLocalMin (a.gauge i α ∘ z) u:=Eventually.of_forall fun v=>hr (mem_range_self v)
  have hd:=hm.hasDerivAt_eq_zero (a.dGauge (by rw [←field_eval];exact hz u))
  have h₁:=hw _ (mem_range_self u)
  have hp:=hstrip (mem_range_self u)
  have h₂:0<α*gap i (z u):=by
    have h₃:=mul_pos ha (h.inside hh hp)
    rw [show α*a.σ t*(a.σ t*gap i (z u))=(α*gap i (z u))*(a.σ t)^2 by ring] at h₃
    exact pos_of_mul_pos_left h₃ (sq_nonneg _)
  have hc:δ≤a.gauge i α (z u):=by
    by_contra! hc
    let v:Plane:=(a.wall (z u),α*gap i (z u))
    have hv:v∈Y:=by
      apply hδ'
      simp [Metric.mem_ball,v,abs_of_pos h₁]
      rw [←abs_mul,abs_of_pos h₂]
      unfold gauge at hc;constructor <;>linarith only [hc,h₁,h₂]
    have hd':a.σ t*a.Rg i α t (z u)<0:=by
      have he:=hsub (show ((a,t),v)∈X ×ˢ Y from ⟨hs,hv⟩)
      change a.σ t*a.Rg i α t (a.restore i α (a.wall (z u),α*gap i (z u)))<0 at he
      rwa [a.entry hi hn] at he
    have hj:=hh.gaps hp
    linarith only [mul_neg_of_neg_of_pos hd' h₁,mul_neg_of_pos_of_neg he (mul_neg_of_pos_of_neg hj.1 hj.2),
      congrArg (fun r=>a.σ t*r) hd]
  exact fun p hp=>hc.trans (hr hp)

theorem Passive.shield (h:a.Passive t i) (hh:a.Inner) (hv:a.Valid):
    ∃S:Set Space,IsClosed S ∧ Lift.up (point i)∉S ∧ ∀ᶠ z:Steps in 𝓝 (a,t),z.1.Inner →
      ∀K,(field (z.1.F z.2)).PeriodicOrbit K → FourCycles.Surrounds K 0 → Lift.up '' K⊆S:=by
  have cs:Continuous (fun s:Steps=>s.1.σ s.2):=by unfold σ;fun_prop
  have hc:∃J:Sheet→ℝ,J a=i ∧ Continuous J ∧ ∀ᶠ z:Steps in 𝓝 (a,t),z.1.Passive z.2 (J z.1):=by
    rcases h with ⟨rfl,hs⟩|⟨rfl,hs⟩
    · exact ⟨u,rfl,cu,((cs.tendsto (a,t)).eventually_const_lt hs).mono fun _ hh=>.inl ⟨rfl,hh⟩⟩
    exact ⟨v,rfl,cv,((cs.tendsto (a,t)).eventually_lt_const hs).mono fun _ hh=>.inr ⟨rfl,hh⟩⟩
  obtain ⟨J,rfl,hc,he⟩:=hc
  obtain ⟨α,δ,hδ,hg⟩:=Passes h hh hv hc he
  let G:=fun u:Steps×Space=>u.1.1.block (J u.1.1) α δ u.2
  let p:=Lift.up (point (J a))
  have hp:G ((a,t),p)<0:=by
    apply lt_of_not_ge
    intro he
    have hh':= (a.block_up (point (J a))).mp he
    rw [gauge,a.chord h.either (h.index hh).ne'] at hh'
    simp [gap,point,(h.index hh).ne'] at hh'
    exact hδ.not_ge hh'
  have cG:Continuous G:=by unfold G block;fun_prop
  obtain ⟨X,hX,Y,hY,hsub⟩:=mem_nhds_prod_iff.mp (cG.continuousAt.eventually_lt_const hp)
  refine ⟨(interior Y)ᶜ,isOpen_interior.isClosed_compl,fun he=>he (mem_interior_iff_mem_nhds.mpr hY),?_⟩
  filter_upwards [hg,hX] with z hz hx hi K hK he v hv hY
  obtain ⟨u,hu,rfl⟩:=hv
  have hh:=hsub (show (z,Lift.up u)∈X ×ˢ Y from ⟨hx,interior_subset hY⟩)
  exact hh.not_ge ((z.1.block_up u).mpr (hz hi K hK he u hu))
end Sheet
end Chambers.Sct.Inlet
