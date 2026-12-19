import LagoonCredit261

/-! A compact set for the upper-saddle motion. A separate
    lower bound on the last angular index will exclude escape. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Keel
structure Plan where
  K:ℝ
  D:ℝ
  q:ℝ
  p:ℝ
  bound:ℝ
  hd:0<D
  hq:0<q
  hp:p<1
  margin:8*q<D*(2+K)
  lift:8/(2+K)+2<bound
structure Fleet (X:Keel) (p:Plan):Prop extends X.North where
  negative:X.base.first≤0
  fixed:X.κ=p.K
  time:p.D≤X.d
  lower:p.q≤X.Q
  upper:X.Q≤p.p
  wide:1+p.q≤X.r
  budget:X.I≤p.bound
variable {X Y:Keel} {p:Plan}
theorem Fleet.bounds (h:X.Fleet p):p.q/(1+p.q)≤X.n ∧ p.q/(1+p.q)≤X.L:=by
  have hl:=h.toNorth
  have hn:=hl.hn
  have hm:=p.hq
  have he: p.q*X.r≤1+p.q:=by linarith only [hl.span,mul_le_mul_of_nonneg_right h.lower (sub_nonneg.mpr h.r.le)]
  have hk:X.n*p.q≤X.L:=by
    have ht:=h.sound.radius
    have hv:=mul_le_mul_of_nonneg_left h.wide hn.le
    unfold n at *
    linarith only [ht,hv]
  constructor <;> apply (div_le_iff₀ (by positivity)).mpr
  · have ht:=mul_le_mul_of_nonneg_left he hn.le
    rw [mul_left_comm,h.sound.radius] at ht
    linarith only [ht,mul_nonneg hm.le (sq_nonneg X.z)]
  unfold n at hk;linarith only [hk,mul_nonneg hm.le (sq_nonneg X.z)]
theorem Fleet.open_edge (h:X.Fleet p) (he:X.i=0):p.q<X.Q ∧ 1+p.q<X.r ∧ X.I<p.bound:=by
  have hp:0<2+X.κ:=by linarith only [h.toNorth.K_low]
  have hh:=h.toNorth.zero_bound he h.negative
  have ht:=mul_le_mul_of_nonneg_right h.time hp.le
  have hv:=p.margin
  have hu:=p.lift
  rw [←h.fixed] at hv hu
  have hm:X.d<8/(2+X.κ):=(lt_div_iff₀ hp).mpr (by linarith only [hh.1,h.q.2])
  exact ⟨by linarith only [hh.1,ht,hv],by linarith only [hh.2,ht,hv],by linarith only [h.toNorth.distance.2.2,hm,hu]⟩
theorem closed_le {v u:Keel→ℝ} (hv:ContinuousAt v X) (hu:ContinuousAt u X)
    (hh:∃ᶠ Y in 𝓝 X,v Y≤u Y):v X≤u X:=by
  by_contra! he
  obtain ⟨_,h,k⟩:=(hh.and_eventually (hu.eventually_lt hv he)).exists
  exact k.not_ge h
theorem closed_eq {v u:Keel→ℝ} (hv:ContinuousAt v X) (hu:ContinuousAt u X)
    (hh:∃ᶠ Y in 𝓝 X,v Y=u Y):v X=u X:=
  le_antisymm (closed_le hv hu (hh.mono fun _ h=>h.le)) (closed_le hu hv (hh.mono fun _ h=>h.ge))
theorem Fleet.limit (h:∃ᶠ Y in 𝓝 X,Y.Fleet p):X.Fleet p:=by
  have hp:=p.hq
  have hpos:0<p.q/(1+p.q):=by positivity
  have hn:0<X.n:=hpos.trans_le (closed_le continuousAt_const cn.continuousAt (h.mono fun _ h=>h.bounds.1))
  have hl:0<X.L:=hpos.trans_le (closed_le continuousAt_const cl.continuousAt (h.mono fun _ h=>h.bounds.2))
  have hr:ContinuousAt Keel.r X:=by
    have hh:1+X.z^2-X.L≠0:=hn.ne';unfold Keel.r;fun_prop
  have hq:ContinuousAt Q X:=by have:=hl.ne';unfold Q;fun_prop
  have hm:p.q≤X.Q:=closed_le continuousAt_const hq (h.mono fun _ h=>h.lower)
  have hj:X.Q≤p.p:=closed_le hq continuousAt_const (h.mono fun _ h=>h.upper)
  have hb:p.D≤X.d:=closed_le continuousAt_const cd.continuousAt (h.mono fun _ h=>h.time)
  have hw:1+p.q≤X.r:=closed_le continuousAt_const hr (h.mono fun _ h=>h.wide)
  have hh:X.base.first≤0:=closed_le cfirst.continuousAt continuousAt_const (h.mono fun _ h=>h.negative)
  have h₁:=hp.trans_le hm
  have h₂:=hj.trans_lt p.hp
  have h₃:=p.hd.trans_le hb
  have h₄:1<X.r:=lt_of_lt_of_le (lt_add_of_pos_right _ hp) hw
  have hz:X.z<0:=by
    have hu:X.z≤0:=closed_le cz.continuousAt continuousAt_const (h.mono fun _ h=>h.toNorth.hz.le)
    refine hu.lt_of_ne ?_
    intro he
    have hk:X.L≤1:=by unfold n at hn;rw [he] at hn;linarith only [hn]
    have hf:X.Q*X.L= -X.B:=by rw [Q,div_mul_cancel₀ _ hl.ne',he];ring
    have hv:0<1+X.B:=by linarith only [hf,h₂,mul_le_mul_of_nonneg_left hk h₁.le]
    rw [X.ell,C,he,zero_mul,mul_zero,sub_zero] at hh
    exact (mul_pos h₃ hv).not_ge hh
  have hg:ContinuousAt gap X:=by
    have:=hz.ne;have:=h₁.ne'
    have:=mul_ne_zero h₁.ne' (pow_ne_zero 2 hz.ne)
    unfold gap S J;fun_prop
  have hi:ContinuousAt Keel.i X:=by have:=hz.ne;have:=h₁.ne';unfold Keel.i S;fun_prop
  have hv:ContinuousAt Keel.w X:=by have:=hz.ne;have:=h₁.ne';unfold Keel.w S;fun_prop
  have hy:X.i≤1:=closed_le hi continuousAt_const (h.mono fun _ h=>h.m.le)
  have he:X.r≤X.w:=closed_le hr hv (h.mono fun _ h=>h.w)
  have ht:0<X.gap:=by
    by_contra! ht
    have hx:X.i=X.w:=by rw [Keel.i,Keel.w,Real.sqrt_eq_zero_of_nonpos ht];ring
    exact (hy.trans_lt (h₄.trans_le he)).ne hx
  have ha:X.Sound:=⟨hl.ne',hn.ne',hz.ne,h₁.ne',ht,div_pos_of_neg_of_neg (sub_neg.mpr h₄) hz⟩
  have hu:X.i<1:=hy.lt_of_ne (by intro e;have hs:=ha.axis;rw [e,sub_self,mul_zero,zero_mul] at hs;linarith only [h₄,hs])
  have hN:X.North:=⟨ha,⟨h₁,h₂⟩,closed_le continuousAt_const hi (h.mono fun _ h=>h.i),hu,h₄,he,h₃,
    closed_le continuousAt_const ha.csig (h.mono fun _ h=>h.sig)⟩
  exact ⟨hN,hh,closed_eq ck.continuousAt continuousAt_const (h.mono fun _ h=>h.fixed),hb,hm,hj,hw,
    closed_le cI.continuousAt continuousAt_const (h.mono fun _ h=>h.budget)⟩
theorem compact_fleet (p:Plan):IsCompact {X:Keel|X.Fleet p}:=by
  let Z:Set Keel:=(Icc (-2) 0 ×ˢ Icc 0 (2*p.bound)) ×ˢ (Icc (-1) 0 ×ˢ Icc (-1) 0)
  have hc:IsCompact Z:=(isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  have ht:IsClosed {X:Keel|X.Fleet p}:=isClosed_of_closure_subset fun _ hx=>Fleet.limit (mem_closure_iff_frequently.mp hx)
  refine hc.of_isClosed_subset ht ?_
  intro X h
  have hu:=h.toNorth
  exact ⟨⟨⟨hu.K_low.le,hu.hk.le⟩,⟨hu.d.le,by change X.d≤_;linarith only [hu.distance.2.1,h.budget]⟩⟩,
    ⟨hu.floor.le,hu.hz.le⟩,hu.B_lim.1.le,hu.B_lim.2.le⟩
end Lagoon.Keel
end Chambers.Sct.Inlet
