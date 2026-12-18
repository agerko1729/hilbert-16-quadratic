import ShoalGaugeSplit261

/-! A match of the two shot endpoints
    yields an actual periodic orbit. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

open Strand (Fan)
variable {v:Site} {c:Knot v}
namespace Spectacle
variable {p:Board v c} {b:Spectacle v p} {w:Site} {x:Plane} {L M R:ℝ}

variable (b)
abbrev V(w:Site):=b.B.slot (p.spot w) b.l
def a(w:Site):=b.B.outD b.κ b.N (p.spot w) b.l
def e(w:Site):=b.B.inD b.κ b.N (p.spot w) b.l
def mid (w:Site) (δ:ℝ):=b.B.centerAt (p.spot w,δ)
def Zone (L M R:ℝ) (w:Site) (x:Plane):=
  x∈b.V w ∧ b.a w x∈Ioo 0 R ∧ b.e w x∈Ioo 0 R ∧ M*b.e w x<L*b.a w x
theorem near_zone (hL:0<L) (hR:0<R) :
    ∀ᶠ z:Site×Plane in 𝓝 (v,p.S.a v),z.2∈b.V z.1 → b.Zone L M R z.1 z.2:=by
  have h:=b.near.self_of_nhds
  have hc:ContinuousAt (fun z:Site×Plane=>(p.spot z.1,z.2)) (v,p.S.a v):=
    (p.analytic_spot.continuousAt.comp (f:=Prod.fst) (x:=(v,p.S.a v)) continuousAt_fst).prodMk continuousAt_snd
  have he:=h.gaps (x:=(p.spot v).2) (right_mem_Icc.mpr h.high.le)
  filter_upwards [hc.eventually (h.compare_near (M/L)),hc.eventually (he.1.eventually_lt_const (h.zeros.1.trans_lt hR)),
    hc.eventually (he.2.eventually_lt_const (h.zeros.2.trans_lt hR)),continuousAt_fst.eventually b.near]
    with z hr ha he hb hx
  have h₁:=hb.out_range hx
  have h₂:=hb.in_range hx
  refine ⟨hx,⟨h₁.1,h₁.2.trans_lt ha⟩,⟨h₂.1,h₂.2.trans_lt he⟩,?_⟩
  have hh:M/L*b.e z.1 z.2<b.a z.1 z.2:=hr hb hx
  rw [div_mul_eq_mul_div,div_lt_iff₀ hL] at hh;linarith only [hh]

variable {b}
namespace Signal
variable (s:b.Signal)
def jump (w:Site) (x:Plane):=s.y (w,b.a w x)-s.z (w,b.e w x)
variable {s}
namespace Uniform
variable (h:s.Uniform L M R w) (hz:b.Zone L M R w x)
include h hz
theorem more:L*b.a w x-p.gap w<s.jump w x:=by
  have hg:=(h.all _ ⟨hz.2.1.1.le,hz.2.1.2⟩).gain hz.2.1.1
  have he:=(h.all _ ⟨hz.2.2.1.1.le,hz.2.2.1.2⟩).limit hz.2.2.1.1
  unfold jump;linarith only [hg,he,h.level,hz.2.2.2]
theorem shots:Nonempty (Dip (F w) (b.B.os b.κ b.N (p.spot w) b.l x) (point w (s.y (w,b.a w x)))) ∧
    Nonempty (Dip (-F w) (b.B.is' b.κ b.N (p.spot w) b.l x) (point w (s.z (w,b.e w x)))):=by
  obtain ⟨ha,he⟩:=h.band.exits hz.1
  rw [ha,he]
  exact ⟨(h.all _ ⟨hz.2.1.1.le,hz.2.1.2⟩).send,(h.all _ ⟨hz.2.2.1.1.le,hz.2.2.1.2⟩).pull⟩
theorem visits:∃ t u,0<t ∧ 0<u ∧ Strand.March.go (F w) x t=point w (s.y (w,b.a w x)) ∧
    Strand.March.go (-F w) x u=point w (s.z (w,b.e w x)):=by
  obtain ⟨⟨i⟩,⟨j⟩⟩:=h.shots hz
  obtain ⟨t,ht,ha⟩:=i.visit
  obtain ⟨u,hu,he⟩:=j.visit
  have hg:=h.band.op hz.1
  have hn:=h.band.ip hz.1
  refine ⟨_,_,add_pos ht hg.pos,add_pos hu hn.pos,?_,?_⟩ <;> rw [←Strand.March.later]
  · exact ha
  exact he
theorem cycle (he:s.jump w x=0):∃ G,(decode w).field.PeriodicOrbit G ∧ x∈G:=by
  obtain ⟨t,u,ht,hu,h₁,h₂⟩:=h.visits hz
  have he':s.y (w,b.a w x)=s.z (w,b.e w x):=sub_eq_zero.mp he
  have hm:vel (F w) x≠0:=by
    intro e
    have hg:=(h.band.op hz.1).level
    change (Strand.March.go (F w) x _).2=b.l at hg
    simp only [Strand.March.go,Strand.March.fixed e,Lift.affine_up] at hg
    exact hz.1.1.1.ne' hg
  have hg:=Strand.March.cycle hm ht hu (by rw [h₁,h₂,he'])
  exact ⟨_,hg,0,Strand.March.zero ..⟩
end Uniform
end Signal
end Spectacle

end Chambers.Sct.Jump.Shoal
