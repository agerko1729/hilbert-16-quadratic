import CorkNode261
import CorkBridge261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet.Bow
variable {a:Sheet}
def lower (a:Sheet) (v:ℝ):Sheet:=((a.q,a.u),(v,a.w))
theorem clip (h:a.Side):X a<2*W₀ a-J a:=by
  have he:0<1-a.q:=sub_pos.mpr h.good.1.2
  have ha:=sub_pos.mpr h.split.2.2
  have hh:=iw h
  have hk:X a< -a.q*a.u:=by unfold X;linarith only [mul_neg_of_pos_of_neg h.good.1.1 h.split.1]
  apply hk.trans
  apply (mul_lt_mul_iff_of_pos_right (cp h)).mp
  unfold J C₀ at *
  rcases le_total 0 (a.q*(1-a.u)+2*a.u) with hr|hr
  · linarith only [hh,mul_nonneg hr ha.le,mul_pos (sub_pos.mpr (h.un.trans one_pos)) (add_pos one_pos (mul_pos he (neg_pos.mpr h.un)))]
  linarith only [hh,mul_nonneg (neg_nonneg.mpr hr) h.split.2.1.le,h.good.1.1,mul_nonneg he.le (sq_nonneg a.u)]
theorem stableNode.positive (hh:stableNode a) (h:a.Side):0<J a:=by
  have hl:=hh.1;have hu:=hh.2
  unfold index at hl hu
  by_contra! hn
  linarith only [hu,mul_pos (sub_pos.mpr (clip h)) (xp h),mul_nonneg (neg_nonneg.mpr hn) hl.le,mul_pos (xp h) hl]
theorem stableNode.down (hh:stableNode a) (h:a.Side) (hv:x∈Ioc a.u a.v):
    (lower a x).Side ∧ stableNode (lower a x):=by
  let b:=lower a x
  have ha:b.Stair:=⟨hv.1,hv.2.trans_lt h.split.1,h.split.2⟩
  have hb:b.Side:=⟨ha.valid h.good.1,ha.2⟩
  have he:X b≤X a:=mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2 _) h.good.1.1.le
  have hx:=clip h
  have hk:=hh.2
  unfold index at hk
  refine ⟨hb,add_pos (hh.positive h) (xp hb),?_⟩
  change 4*W₀ a*X b<(J a+X b)^2
  linarith only [hk,mul_nonneg (sub_nonneg.mpr he) (show 0≤4*W₀ a-2*J a-X a-X b by linarith only [hx,he])]
def lip (a:Sheet):=a.u+J a/(1+a.q)
theorem hinge (h:a.Side):(A a+a.v)*a.P=(1+a.q)*(a.v-lip a):=by
  rw [key h];unfold lip
  rw [sub_add_eq_sub_sub,mul_sub (1+a.q),mul_div_cancel₀ _ (add_pos one_pos h.good.1.1).ne']
  unfold J;ring
theorem threshold (h:a.Side):0≤A a+a.v ↔ lip a≤a.v:=by
  constructor
  · intro hv
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((hinge h) ▸ mul_nonneg hv h.good.leading.le) (add_pos one_pos h.good.1.1))
  intro hv
  exact nonneg_of_mul_nonneg_left ((hinge h).symm ▸ mul_nonneg (add_pos one_pos h.good.1.1).le (sub_nonneg.mpr hv)) h.good.leading
theorem ct (h:a.Side):ContinuousAt (fun a:Sheet=>R a*M a-L a*D a) a:=by
  have hp:1+2*a.1.1≠0:=h.good.leading.ne'
  have hq:1-a.1.1≠0:=(sub_pos.mpr h.good.1.2).ne'
  have hv:1+(1+2*a.1.1-a.1.1*(1+a.1.2+a.2.1+a.2.2))/(1+2*a.1.1)≠0:=(add_pos one_pos (pos h)).ne'
  unfold R M L D Q A B P q u v w;fun_prop
theorem cs (h:a.Side):ContinuousAt (fun a:Sheet=>a.sign) a:=by
  have hu:1-a.1.2≠0:=(sub_pos.mpr (h.un.trans one_pos)).ne'
  have hv:1-a.2.1≠0:=(sub_pos.mpr (h.split.1.trans one_pos)).ne'
  have hw:1-a.2.2≠0:=(sub_pos.mpr h.split.2.2).ne'
  unfold sign V Z B P q u v w;fun_prop
theorem safe.near (ha:safe a) (h:a.Side):∀ᶠ b in 𝓝 a,safe b:=by
  rcases ha with ha|ha|ha
  · exact ((continuousAt_fst.fst).eventually_const_lt ha).mono fun _ h=>.inl h
  · have hv:Continuous (fun b:Sheet=>b.B-(4-2*b.q)):=by unfold B q u v w;fun_prop
    exact (hv.continuousAt.eventually_lt_const (sub_neg.mpr ha)).mono fun _ h=>.inr (.inl (sub_neg.mp h))
  exact ((ct h).eventually_lt_const (sub_neg.mpr ha)).mono fun _ h=>.inr (.inr (sub_neg.mp h))
end Sheet.Bow
end Chambers.Sct.Inlet
