import LagunaStill261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Hit
open Sheet (Steps out cout)
variable {a:Sheet}
def Solo (w:Steps):=∃x,Down (out w) x ∧ ∀y,x<y → (∀z∈Icc x y,Ready (out w,z)) → D (out w,y)≤0
theorem Solo.of_one (hv:a.Valid) (ht:t∈Ioo 0 a.cap) (hr:a.F t∈U) (hn:(sizes (a.F t) 0).2=1)
    (he:t∈hv.route.seen):Solo (a,t):=by
  have hb:=hv.narrow ht
  have hz:=(a.mark t).1
  have hp:=(noPair_near hr hz hn.le).self_of_nhds hz
  obtain ⟨x,hx⟩:=(seen hv ht).mp he
  have hne:∀z,x<z→¬Root (a.F t) z:=by
    intro z hlt h
    obtain ⟨G,hG,hi⟩:=hx.1.orbit hz
    obtain ⟨H,hH,hj⟩:=h.orbit hz
    have hm:=(a.peg_polar hb.le hG hi).1
    have hs:=periodic_guard (hv.rotor hb) (hv.hp _) hG hm
    rw [←hp ⟨hG,hm⟩ ⟨hH,(a.peg_polar hb.le hH hj).1⟩] at hj
    exact inner_ne (peg_lt (hs.orbit_rim hG hj) hx.1.radius hlt) hi
  have hs:deriv (FourCycles.Confinement.delta (field (a.F t)) 0) x<0:=by
    refine lt_of_le_of_ne hx.2 ?_
    have he:=(field_eval _ _).trans hz
    have hu:FourCycles.Confinement.HasRay (field (a.F t)) 0 x:=hx.1.1
    obtain ⟨G,_,hP⟩:=hu.orbit he (sub_eq_zero.mp hx.1.2)
    rw [FourCycles.Confinement.delta_eq hu he,sub_ne_zero]
    exact fun e=>nonneutral hr (Return.unit_implies_neutral hP e)
  have ha:∀ᶠ u in 𝓝[>] x,D (a.F t,u)<0:=by
    rcases hx.1.signed hr with he|he
    · exact (hs.not_ge he.up).elim
    exact he.1
  refine ⟨x,hx,?_⟩
  intro y hxy hh
  by_contra! hn
  obtain ⟨u,hu,hu'⟩:=((show ∀ᶠ z in 𝓝[>] x,z∈Ioo x y from Ioo_mem_nhdsGT hxy).and ha).exists
  have hret:∀z∈Icc u y,Ready (a.F t,z):=fun z hz=>hh z ⟨hu.1.le.trans hz.1,hz.2⟩
  have hc:ContinuousOn (fun z=>D (a.F t,z)) (Icc u y):=fun z hu=>
    ((regular (hret z hu) hz).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  obtain ⟨z,hz,he⟩:=intermediate_value_Icc hu.2.le hc ⟨hu'.le,hn.le⟩
  exact hne z (hu.1.trans_le hz.1) ⟨hret z hz,he⟩
end Hit
namespace Sheet
variable {a:Sheet}
theorem Side.generic (h:a.Side) (ht:0<t):Generic (a.F t):=by
  apply (h.good.range t).generic
  simp [Node.Elliptic.key,F]
  exact ⟨⟨(add_pos one_pos h.good.1.1).ne',h.good.leading.ne'⟩,(add_pos h.bp ht).ne'⟩
theorem Coal.openings (h:a.Coal f) (ho:(field f).cycles.encard=1):∀ᶠ t in 𝓝[>] (0:ℝ),
    a.F t∈U ∧ (sizes (a.F t) 0).2=1 ∧ Hit.Solo (a,t):=by
  have hm:=h.2.2
  have hv:=h.1.good
  obtain ⟨u,hu⟩:=hv.seen_of_trap hm.trap
  have hc:Tendsto a.F (𝓝[>] (0:ℝ)) (𝓝 (a.F 0)):=(a.continuous.tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [Ioo_mem_nhdsGT hu.choose_spec.choose_spec.ht.1,
    hc.eventually (hm.toPort.traced hm.safe hm.trap),hc.eventually h.2.1,hc.eventually hm.uniform] with t ht ha hr hp
  have hx:=hv.retreat hu ht.1 ht.2
  have hz:a.F t∈Hopf.plus:=⟨(a.mark _).1,ht.1.trans_eq (a.mark _).2.1.symm⟩
  have he:=(ha hz).assess (h.1.generic ht.1)
  have hs:=Lagoon.one_at (hr hz he) (hp hz.1) hz.1 ho
  exact ⟨he,hs,Hit.Solo.of_one hv hx.choose_spec.choose_spec.ht he hs hx⟩
theorem Coal.solo (h:a.Coal f) (ho:(field f).cycles.encard=1):(a,0)∈closure {z|Hit.Solo z}:=by
  have ht:Tendsto (fun t:ℝ=>(a,t)) (𝓝[>] 0) (𝓝 (a,0)):=tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  exact mem_closure_iff_frequently.mpr (ht.frequently ((h.openings ho).mono fun _ h=>h.2.2).frequently)
end Sheet
end Chambers.Sct.Inlet
