import LagoonSteering261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon
namespace Sec
variable (c:Sec)
def lift(t:ℝ):Keel:=((c.κ,c.U t),(c.Z t,c.bn t))
def vector:Keel:=((0,1),(c.z',c.b'))
theorem lift0(hp:c.P≠0):c.lift 0=Keel.of c:=by rw [lift,c.u0,c.z0,c.b0 hp];rfl
variable {c}
namespace Live
variable (h:c.Live) (hp:c.P≠0)
include h hp
theorem dlift:HasDerivAt c.lift c.vector 0:=
  ((hasDerivAt_const _ _).prodMk (h.du hp)).prodMk (c.dz.prodMk (h.db hp))
theorem rate:(Keel.of c).slope c.vector 0=Hold.E c.steer:=by
  have he:(Keel.of c).speed c.vector 0=c.h':=by
    unfold Keel.speed Keel.of vector Keel.κ Keel.d Keel.B Keel.z
    dsimp only
    rw [key]
    unfold h' b' A B l'
    field_simp
    unfold P;ring
  rw [Keel.slope,he]
  unfold Hold.E steer vector Keel.κ Keel.d Keel.B;dsimp only;rw [mul_div_cancel₀ _ (by norm_num)];ring_nf
theorem oar (hk:0<c.strength):(Keel.of c).Pilot c.vector:=⟨c.steer,c.α,(Keel.fromBase c).symm ▸ h.pass hp hk,h.rate hp⟩
theorem lift_eq:∀ᶠ t in 𝓝 (0:ℝ),Keel.of (c.bend t)=c.lift t:=by
  filter_upwards [h.partner hp] with t ht
  have hb:(c.bend t).B=c.bn t:=congrArg Base.b ht.2.2
  have hd:(c.bend t).d=c.U t:=congrArg Base.d ht.2.2
  have hz:(c.bend t).α=c.Z t:=by
    have hv:1-(c.bend t).r≠0:=sub_ne_zero.mpr ht.1.2.1.symm
    rw [Sec.α,show (c.bend t).ω=(1-(c.bend t).r)/c.Z t from rfl]
    by_cases hj:c.Z t=0
    · simp [hj]
    field_simp
  exact Prod.ext (Prod.ext ht.2.1.2.1 hd) (Prod.ext hz hb)
theorem guides:∀ᶠ t in 𝓝 (0:ℝ),(c.lift t).Q=c.q ∧ (c.lift t).κ=c.κ ∧ (c.lift t).I=c.I ∧ (c.lift t).r=c.root t:=by
  filter_upwards [h.lift_eq hp,h.partner hp] with t he ht
  rw [←he,ht.1.from_q,ht.1.from_r]
  exact ⟨ht.2.1.1,ht.2.1.2.1,ht.2.1.2.2,rfl⟩
end Live
end Sec
namespace Keel
variable {X:Keel} {b:Bool}
theorem Route.oar (h:X.Route b) (ho:(field f).cycles.encard=1) (hw:X.fringe b f):
    ∃v:ℝ→Keel,Tendsto v (𝓝 0) (𝓝 X) ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),(v t).dark b f ∧
      (v t).Q=X.Q ∧ (v t).κ=X.κ ∧ (v t).I=X.I ∧ X.d<(v t).d ∧ (if b then X.r<(v t).r else (v t).r<X.r):=by
  let c:=(X.decode b).arm b
  have he:of c=X:=h.1.back
  have hv:c.Live:=h.1.2.1.live
  have hp:0<c.P:=h.1.2.1.good.leading
  have ht:0<c.d:=h.1.2.2.trans_eq (congrArg d he).symm
  have hs:=hv.oar hp.ne' (h.1.2.1.strong h.1.sail.knot)
  rw [he] at hs
  have hz: c.lift 0=X:=(c.lift0 hp.ne').trans he
  have hd:=hv.dlift hp.ne'
  have hr:∀ᶠ t in 𝓝[>] (0:ℝ),if b then c.r<c.root t else c.root t<c.r:=by
    have hr:=hv.1
    have hg:=hv.gait hp ht.le
    cases b
    · have hu:c.r<1:=h.1.2.1.pos.2.1
      have hz:0<c.α:=div_pos (sub_pos.mpr hu) hv.2.2
      have hh:c.rp<0:=div_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr)) hz) hg) (by positivity)
      exact (less_right (hv.dr hp.ne') hh).mono fun _ h=>h.trans_eq (hv.r0 hp.ne')
    have hu:1<c.r:=h.1.2.1.pos.2.2
    have hz:c.α<0:=div_neg_of_neg_of_pos (sub_neg.mpr hu) hv.2.2
    have hh:0<c.rp:=div_pos
      (mul_pos (mul_pos_of_neg_of_neg (neg_neg_of_pos (sq_pos_of_pos hr)) hz) hg) (by positivity)
    exact (more_right (hv.dr hp.ne') hh).mono fun _ h=>(hv.r0 hp.ne').symm.trans_lt h
  refine ⟨c.lift,hz ▸ hd.continuousAt.tendsto,?_⟩
  filter_upwards [hs.arc h ho hw hz hd,(hv.guides hp.ne').filter_mono nhdsWithin_le_nhds,
    more_right (hv.du hp.ne') zero_lt_one,hr] with t hh hj hk hm
  rw [←he,hv.from_q,hv.from_r,hj.2.2.2]
  exact ⟨hh,hj.1,hj.2.1,hj.2.2.1,c.u0.symm.trans_lt hk,hm⟩
end Keel
end Lagoon
end Chambers.Sct.Inlet
