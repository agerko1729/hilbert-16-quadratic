import HoldSecond261
open Set Filter Function
open scoped Topology
noncomputable section
namespace FourCycles.Confinement.Hopf
variable {F : Field} {a : Plane} {ε : ℝ}
theorem one_birth (h : ZeroTrace F a) (hz : F.eval a = 0) (he : 0 < ε) :
    ∃ L > (0:ℝ), ∀ᶠ d in 𝓝 (Flow.coefficients F,a), (Flow.field d.1).eval d.2 = 0 →
      (∀ x ∈ Ioo 0 L, HasRay (Flow.field d.1) d.2 x) ∧
      (∀ r < L, ∀ s, Bands (delta (Flow.field d.1) d.2) 1 s r →
        ∃ G, (Flow.field d.1).PeriodicOrbit G ∧ G⊆Metric.ball d.2 ε ∧ Surrounds G d.2) := by
  classical
  obtain ⟨H⟩ := h.sectionFlow
  obtain ⟨R,hR,hR'⟩ := enclosed h hz
  let ρ := min R ε
  have hρ : 0 < ρ := lt_min hR he
  have hrR : ρ ≤ R := min_le_left _ _
  have hre : ρ ≤ ε := min_le_right _ _
  obtain ⟨L,hL,hnear⟩ := prod_radius ((hasRay H h).and
    ((Signed.physical H).and (track H h hρ)))
  refine ⟨L,hL,?_⟩
  filter_upwards [hnear,hR'] with d hd hR' heq
  let B := Flow.field d.1
  let b := d.2
  let v := fun r => Signed.gap H (d,r)
  have near (x) (hx : x ∈ Ioo 0 L) := hd x (by simpa [abs_of_pos hx.1] using hx.2)
  have ray (x) (hx : x ∈ Ioo 0 L) := (near x hx).1 heq hx.1
  have eqn (x) (hx : x ∈ Ioo 0 L) : delta B b x = x * v x := (near x hx).2.1 hx.1 heq
  refine ⟨ray,?_⟩
  intro r hr s hb
  have hc : ContinuousOn (delta B b) (Ioc 0 r) := by
    intro x hx
    exact (((ray _ ⟨hx.1,hx.2.trans_lt hr⟩).regular heq).1.continuousAt.sub
      continuousAt_id).continuousWithinAt
  obtain ⟨S,hS,hs⟩ := hb.roots hc
  let x := S.orderEmbOfCardLe hS.ge
  have hx (i : Fin 1) := hs _ (S.orderEmbOfCardLe_mem hS.ge i)
  have hrx (i : Fin 1) : x i ∈ Ioo 0 L := ⟨(hx i).1.1,(hx i).1.2.trans hr⟩
  have he' (i : Fin 1) : v (x i) = 0 :=
    (mul_eq_zero.mp ((eqn _ (hrx i)).symm.trans (hx i).2)).resolve_left (hrx i).1.ne'
  have ho (i : Fin 1) := (ray _ (hrx i)).orbit heq (sub_eq_zero.mp (hx i).2)
  choose Γ hΓ hP using ho
  have hm (i : Fin 1) : launch b (x i) ∈ Γ i := ((hΓ i).symm.subset (mem_singleton _)).1
  have hball (i : Fin 1) : Γ i ⊆ Metric.ball b ρ :=
    ((near _ (hrx i)).2.2 heq _ (hP i).periodic (hm i)).2
      ((root_iff H d (hrx i).1.ne').1 (he' i))
  have hsur (i : Fin 1) := hR' heq _ (hP i).periodic ((hball i).trans (Metric.ball_subset_ball hrR))
  exact ⟨Γ 0,(hP 0).periodic,(hball 0).trans (Metric.ball_subset_ball hre),hsur 0⟩
end FourCycles.Confinement.Hopf
namespace Chambers.Hopf
open FourCycles.Confinement.Hopf (Bands inner_sign near_good one_birth)
variable {f:Coeff} {ε:ℝ}
theorem Steps.wall_birth (hs:Steps (-1) 2 (f,0)) (he:0<ε) :
    ∀ᶠ k in 𝓝 f,k∈plus → ∃G,(field k).PeriodicOrbit G ∧ G⊆Metric.ball 0 ε ∧ FourCycles.Surrounds G 0:=by
  obtain ⟨hz,ht,P,hs,_⟩:=hs
  obtain ⟨L,hL,hb⟩:=one_birth ht ((field_eval _ _).trans hz) he
  have hh:0<P.c*(-1):=by simpa [flip] using hs
  obtain ⟨s,hs,hw⟩:=stable_test P ht hh hL
  have hd:Continuous (fun k:Coeff=>(k,(0:Plane))):=by fun_prop
  filter_upwards [(hd.tendsto f).eventually ((params.tendsto (f,0)).eventually (hb.and (near_good ht))),
    (hd.tendsto f).eventually hw] with k hk htest hp
  have heq:=(field_eval _ _).trans hp.1
  obtain ⟨hr,hb⟩:=hk.1 heq
  have ht':0<(field k).trace 0*1:=by rw [field_trace,mul_one];exact hp.2
  obtain ⟨r,hi,hv⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 s from
    Ioo_mem_nhdsGT hs.1).and ((inner_sign (hk.2 heq) ht').filter_mono nhdsWithin_le_nhds)).exists
  have hpos:=Bands.start hi.1 (hv (hr _ ⟨hi.1,hi.2.trans hs.2⟩))
  exact hb s hs.2 _ (hpos.next hi.2 (htest hp.1))
end Chambers.Hopf
namespace Chambers.Wheel
variable {f:Coeff}
theorem Rotor.early (h:Rotor f) (hs:Hopf.Steps (-1) 2 (f,0)):
    ∀ᶠ k in 𝓝 f,vel k 0=0 → Held k:=by
  obtain ⟨A,hA,B,hB,hAB⟩:=mem_nhds_prod_iff.mp h.spin_close
  obtain ⟨ε,he,hsub⟩:=Metric.nhds_basis_closedBall.mem_iff.mp hB
  filter_upwards [hA,(hs.wall_birth he).eventually_nhds] with k hk hb hz
  refine ⟨Metric.closedBall 0 ε,isCompact_closedBall _ _,?_,?_⟩
  · intro p hp ht
    by_contra hn
    have hh:=hAB (show (k,p)∈A×ˢB from ⟨hk,hsub hp⟩) hz hn
    simp [spin,ht,Affine.wedge] at hh
  filter_upwards [hb] with v hv hv'
  obtain ⟨G,hG,hb,he⟩:=hv hv'
  exact ⟨G,hG,hb.trans Metric.ball_subset_closedBall,he⟩
end Chambers.Wheel