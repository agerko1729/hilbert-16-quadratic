import CrowdBeacon261
import CrowdNormalizedSix261
/-! The remaining single-cycle alternatives after all
contracting-saddle weak attractors have been joined.
Both use the same secant domain and opposite times. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {P : SecPair.Base} {f : Coeff}

structure Quarter (P : SecPair.Base) : Prop extends Lobe P where
  trace : 0<P.d
  sign : P.first<0
  real : 0<P.r
  seat : 0<landing P

def Exterior (f : Coeff) := ∃P,Quarter P ∧ Hatched (twin P).W ∧
    Bench.Lit (twin P) ∧ Hopf.approaches f (twin P).W
def Bare (f : Coeff) := ∃P,Quarter P ∧ Hopf.Clean P.W 0 ∧ Hopf.approaches f P.W

theorem twin_twice (P : SecPair.Base) : twin (twin P)=P := by
  simp [twin,SecPair.Base.x,SecPair.Base.r,SecPair.Base.u,SecPair.Base.v]
theorem twin_seat (P : SecPair.Base) : landing (twin P)=landing P := by
  unfold landing;rw [twin_a];change _+(-P.x)*(-P.r)=_;ring

theorem Beacon.left (h : Beacon P f) (hd : P.d<0) (hr : P.r<0) : Landed f ∨ Exterior f := by
  let F:=make P.x P.u P.r
  have hc : Continuous F := by unfold F make;fun_prop
  have he : F P.a=P := make_self P
  have ht : Tendsto F (𝓝[>] P.a) (𝓝 P) := by
    have he' := hc.tendsto P.a
    rw [he] at he'
    exact he'.mono_left nhdsWithin_le_nhds
  have hl := Bench.light h.toLobe h.dark hd.le
  have hs : ∀ᶠ t in 𝓝[>] P.a, (F t).first≠0 := by
    by_cases hz : P.first=0
    swap
    · exact ht.eventually (SecPair.Base.cont_first.continuousAt.eventually_ne hz)
    have hb : Edge.den P.x P.u P.r<0 := by
      unfold Edge.den SecPair.Base.d at *
      linarith only [hd,mul_neg_of_pos_of_neg h.toLobe.up hr]
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    apply ne_of_lt
    rw [first_formula,Edge.linear] at hz
    rw [first_formula,show (F t).a=t from make_a ..]
    change coef P.x P.u P.r t<0
    rw [Edge.linear];linarith only [hz,mul_lt_mul_of_neg_left (show P.a<t from ht) hb]
  have hj := (SecPair.Base.contW.tendsto P).comp ht
  obtain ⟨t,ht,hw,hp,hk,hf,hv⟩ := (eventually_mem_nhdsWithin.and ((ht.eventually h.toLobe.near).and
    ((ht.eventually (hl.near h.toLobe)).and ((hj.eventually h.forced.near).and ((hj.eventually h.joined.near).and hs))))).exists
  have ha : 0<landing (F t) := by
    have he:=h.side
    unfold landing at he ⊢
    rw [show (F t).a=t from make_a ..]
    change 0<t+P.x*P.r
    linarith only [he,show P.a<t from ht]
  rcases lt_or_gt_of_ne hv with hn|hn
  · exact .inl ((show Bench.Thread (F t) from ⟨hw,hr.le,hd,ha,hn,hp⟩).joins hf)
  have hg : Quarter (twin (F t)) := ⟨hw.twin,by rw [twin_d];exact neg_pos.mpr hd,
    by rw [twin_first];exact neg_neg_of_pos hn,neg_pos.mpr hr,by rwa [twin_seat]⟩
  right;refine ⟨_,hg,?_⟩
  rw [twin_twice];exact ⟨hk,hp,hf⟩

theorem Beacon.reduced (h : Beacon P f) (ho : (field f).cycles.encard≤1) :
    Landed f ∨ Exterior f ∨ Bare f := by
  rcases lt_trichotomy P.d 0 with hd|hd|hd
  · rcases lt_trichotomy P.r 0 with hr|hr|hr
    · exact (h.left hd hr).imp_right Or.inl
    · exact .inl (h.toLobe.from_zero hr hd h.joined)
    exact .inl (h.toLobe.from_right hr hd h.side h.joined)
  · exact .inl (h.flat hd)
  have hf:=h.toLobe.born_sign hd h.forced
  have hr:=h.toLobe.rightward hd hf.le
  rcases h.side.eq_or_lt with ha|ha
  · exact .inl (h.toLobe.axis_join hr ha.symm h.joined)
  exact .inr (.inr ⟨P,⟨h.toLobe,hd,hf,hr,ha⟩,h.toLobe.clean_right hd ha h.forced h.joined ho,h.joined⟩)

theorem single_reduced {x : SecWeak.Row} (hx : profile x=(1,1,2,1)) (h : sizes x 0=(1,1)) :
    Landed (reflect x) ∨ Exterior (reflect x) ∨ Bare (reflect x) := by
  rcases arrival hx (congrArg Prod.snd h) with hr|hr
  · exact .inl hr
  obtain ⟨P,hp⟩ := hr.beacon
  have ht : sizes (reflect x) 0=(1,1) := by
    simpa only [flipY_zero] using (sizes_reflect x 0).symm.trans h
  exact hp.reduced (le_of_eq (congrArg Prod.fst ht))

theorem single_conditional (he : ∀f,Exterior f → Landed f) (hb : ∀f,Bare f → Landed f)
    {x y : SecWeak.Row} (hx : profile x=(1,1,2,1)) (hy : profile y=(1,1,2,1))
    (h : sizes x 0=(1,1)) (k : sizes y 0=(1,1)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  have hf {f : Coeff} (h : Landed f ∨ Exterior f ∨ Bare f) := h.elim id (fun h=>h.elim (he _) (hb _))
  have hj := (hf (single_reduced hx h)).joins (hf (single_reduced hy k))
  apply SecWeak.row_component
  simpa [orient,reflect_twice] using orient_joined (false,true) hj
end Chambers.Fence.Crowd
