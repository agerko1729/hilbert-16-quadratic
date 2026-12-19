import JettyWidth261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Jetty.Triangle
variable {v w:Space} {x y l u s b K:ℝ}
variable {M U a d:ℝ}
structure Bounds (v:Space) (s U M a K:ℝ):Prop where
  basis:Basis v
  exp:s∈Ioo 0 1
  large:1<U
  size:1<M
  tol:a∈Ioo 0 1
  positive:0<K
  top:M+M^2<K*(U+1)^(-s)
  high:M<a*(K*(U+1)^(-s))
  weight:∀ y∈Icc 0 U,3*a<Triangle.weight v s y
  all:Bounded v U M
  cap:N v+e v*M<U
  unit:e v<1
theorem Basis.draw (h:Basis v) (he:e v=0) (hs:s∈Ioo 0 1) (ht:0<weight v s 0):
    ∃U M a K,∀ᶠ w in 𝓝 v,Bounds w s U M a K:=by
  obtain ⟨U,hU,b,hb,hh⟩:=h.choose he ht
  obtain ⟨a,ha,ha'⟩:=exists_between (lt_min zero_lt_one (div_pos hb (by norm_num: (0:ℝ)<3)))
  have h₁:3*a<b:=by linarith only [(lt_min_iff.mp ha').2]
  obtain ⟨M,hM,hv⟩:=h.bounded he U
  have hz:1<U:=h.size.trans hU
  have hs':0<(U+1)^(-s):=Real.rpow_pos_of_pos (by linarith) _
  obtain ⟨K,hK⟩:=exists_gt (max ((M+M^2)/(U+1)^(-s)) (M/a/(U+1)^(-s)))
  have hk:0<K:=(show 0<(M+M^2)/(U+1)^(-s) by positivity).trans (max_lt_iff.mp hK).1
  have hk':M<a*(K*(U+1)^(-s)):=by
    rw [mul_comm a,←div_lt_iff₀ ha,←div_lt_iff₀ hs'];exact (max_lt_iff.mp hK).2
  have hd:N v+e v*M<U:=by rwa [he,zero_mul,add_zero]
  have hu:e v<1:=by rw [he];exact zero_lt_one
  refine ⟨U,M,a,K,?_⟩
  filter_upwards [h.stable,hh,hv,(h.rates.1.add (continuousAt_snd.mul continuousAt_const)).eventually_lt_const hd,
    continuousAt_snd.eventually_lt_const hu] with w hw hh hv hd hu
  exact ⟨hw,hs,hz,hM,⟨ha,(lt_min_iff.mp ha').1⟩,hk,(div_lt_iff₀ hs').mp (max_lt_iff.mp hK).1,hk',
    fun y hy=>h₁.trans (hh y hy),hv,hd,hu⟩
theorem Bounds.cut (h:Bounds v s U M a K) (he:0<e v) (i:Wing v l u):u<U:=by
  have hp: u-N v<e v*M:=(le_abs_self _).trans_lt (h.basis.turn_bound h.large he h.all i).1
  linarith only [hp,h.cap]
theorem Bounds.fits (h:Bounds v s U M a K) (he:0<e v) (i:Wing v l u)
    (hb:b∈Icc 0 1) (hd:0<d) (hl: -(a*d)≤lag v-b*(M+1))
    (hR:∀ y,d*e v≤y+b*e v → rail v b s K y<a)
    (hy:y∈Icc l u) (hD:d*e v≤y+b*e v):|i.X y-edge v y|≤rail v b s K y:=by
  have hu:=h.cut he i
  have hc (z:ℝ) (hz:z∈Icc y u):d*e v≤z+b*e v:=by linarith only [hz.1,hD]
  have hw (z:ℝ) (hz:z∈Icc y u):e v*(K*(U+1)^(-s))≤rail v b s K z:=by
    apply minimum he h.exp.1 h.positive ((mul_pos hd he).trans_le (hc _ hz))
    linarith only [hz.2,hu,h.unit,mul_le_mul_of_nonneg_right hb.2 he.le]
  have hv:|i.X u-edge v u|<rail v b s K u:=
    ((h.basis.turn_bound h.large he h.all i).2.trans (mul_lt_mul_of_pos_left h.top he)).trans_le (hw _ ⟨hy.2,le_rfl⟩)
  apply i.bound h.basis hy.1 he hb.1 h.positive hv _ y ⟨le_rfl,hy.2⟩
  intro z hz x hx
  have hv:=Ioo_subset_Icc_self hz
  have hj:z∈Icc 0 U:=⟨((i.bot.trans_le hy.1).trans hz.1).le,(hz.2.trans hu).le⟩
  have hm:=h.all.get hj
  have hx':|x-edge v z|<a:=hx.trans_lt (hR z (hc z hv))
  have hh:x≤M+1:=by linarith only [(abs_lt.mp hx').2,(abs_lt.mp hm.2.2.2.2).2,h.tol.2]
  have hk:=lower h.basis he h.exp hd h.tol.1 (hc _ hv)
    (hl.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hh hb.1) _)) (h.weight z hj) hx'
  have ht:=mul_le_mul_of_nonneg_left (hw z hv) h.tol.1.le
  have h₁:=mul_lt_mul_of_pos_left (hm.1.trans h.high) he
  exact lt_of_lt_of_le (by linarith only [h₁,ht]:e v*|err v z|<a*rail v b s K z)
    (mul_le_mul_of_nonneg_right hk.le ((abs_nonneg _).trans hx))
end Chambers.Jetty.Triangle