import SctGlideJet261
import SctGlideMark261

/-! Make the comparison strict across the mark-saddle
    axis and at the saddle corner. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Glide
open Chambers.Affine Cut
variable (P : Base) {p : Plane}
def addend (x : Plane) : Plane := (x.2,x.1*I P x)
def extra (x : Plane) := reaction P (addend P) (stage 0) x
def lift (e : ℝ) (x : Plane) := jet P x+e • addend P x
theorem sc : ContDiff ℝ 1 (addend P) := by unfold addend I;fun_prop
theorem ce : Continuous (extra P) := by
  apply continuous_iff_continuousAt.mpr;intro x
  have h : ContinuousAt (fun y : Plane=>(stage 0,y)) x:=continuousAt_const.prodMk continuousAt_id
  exact (continuous_reaction (P:=P) (q:=stage 0) ((sc P).contDiffAt (x:=x))).comp (f:=fun y=>(stage 0,y)) (x:=x) h

theorem lifted (h : den P p≠0) (e : ℝ) :
    reaction P (lift P e) (stage (E P)) p=reaction P (jet P) (stage (E P)) p+e • extra P p := by
  have hd:=((smooth P h).differentiableAt one_ne_zero).hasFDerivAt.add
    ((((sc P).differentiable one_ne_zero p).hasFDerivAt).const_smul e)
  change HasFDerivAt (lift P e) _ p at hd
  rw [extra,stage_reaction,stage_reaction,stage_reaction,hd.fderiv,show changeAt 0 p=0 from sub_self _]
  ext <;>simp [Lyap.homD,lift] <;>ring

theorem up (ha : 0<P.a) : vertical P (addend P (1,0)) := by
  obtain ⟨_,_,h₁,h₂,_⟩:=colors ha
  simp [vertical,addend,I]
  exact ⟨ha,mul_neg_of_neg_of_pos h₁ ha,mul_pos h₂ ha⟩
theorem vert (ha : 0<P.a) {e : ℝ} (he : 0<e) : vertical P (lift P e (1,0)) := by
  rw [lift,peg,zero_add]
  obtain ⟨h₁,h₂,h₃⟩:=up P ha
  exact ⟨mul_pos he h₁,by change _*(e*_)<e*_;linarith only [mul_lt_mul_of_pos_left h₂ he],
    by change e*_<_*(e*_);linarith only [mul_lt_mul_of_pos_left h₃ he]⟩

theorem axis (ha : 0<P.a) (hc : cone P p) (hp : p≠0) (hy : p.2=0) : complete P p (extra P p) := by
  rcases eq_or_ne p (1,0) with rfl|hn
  · rw [extra,peg_reaction];exact (up P ha).corner ha
  left
  have hx : p.1≠0:=fun e=>hp (Prod.ext e hy)
  obtain ⟨_,_,ha,hb,_⟩:=colors ha
  have ht : p.1<1:=by simpa using hc.strict hn ha hb
  let x:=Flux.ray p (vel P.W p)
  have h₀ : x 0=p:=by simp [x,Flux.ray]
  have hd : HasDerivAt x (vel P.W p) 0 := Flux.ray_deriv ..
  have h₁ := ((sc P).differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd h₀.symm
  have hc : HasDerivAt (fun z=>(x z).2) (fderiv ℝ (addend P) p (vel P.W p)).1 0:=h₁.fst
  have hu : (fderiv ℝ (addend P) p (vel P.W p)).1=(vel P.W p).2 := hc.unique hd.snd
  have hh : wedge (extra P p) (vel P.W p)=p.1^2*(1-p.1)*(1-p.1+(I P p)^2) := by
    rw [extra,stage_reaction,show changeAt 0 p=0 from sub_self _,derivative]
    simp only [wedge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,hu]
    simp [force,DF,F,Q,T,addend,hy];ring
  rw [hh];have:=sub_pos.mpr ht;positivity

structure Good : Prop where
  gap : FieldGap P
  h : 0<H P
  y : 0<Y P
  mass : 0<K P
  n : 0≤N P
  weak : 0<P.first
  neg : P.d<0

variable {P}
theorem Good.positive (h : Good P) (hc : cone P p) (hy : p.2≠0) : 0<main P p := by
  obtain ⟨_,_,ha,hb,_⟩:=colors h.gap.1
  have ht : p.1<1:=by simpa using hc.strict (fun e=>hy (congrArg Prod.snd e)) ha hb
  have hs : 0< -s P := by
    unfold s;rw [←neg_div];have:=h.mass;have:=h.y;have:=h.h
    rw [show -(-3*K P*Y P)=3*K P*Y P by ring];positivity
  have:=sub_pos.mpr ht;have:=h.weak;have:=neg_pos.mpr h.neg;have:=h.n;have:=h.y
  unfold main
  rw [show -s P*P.first*(1-p.1)*p.2^2-P.d*N P*Y P*p.2^4=
    -s P*P.first*(1-p.1)*p.2^2+(-P.d)*N P*Y P*p.2^4 by ring]
  positivity
theorem Good.nonneg (h : Good P) (hc : cone P p) : 0≤main P p := by
  rcases eq_or_ne p.2 0 with he|he
  · simp [main,he]
  exact (h.positive hc he).le

def value (P : Base) (z : ℝ×Plane) := main P z.2+z.1*wedge (extra P z.2) (vel P.W z.2)
theorem cval : Continuous (value P) := by
  have hv : Continuous (fun z : ℝ×Plane=>extra P z.2) := (ce P).comp continuous_snd
  have he : Continuous (fun z : ℝ×Plane=>vel P.W z.2) := by unfold vel hom; fun_prop
  have hm : Continuous (fun z : ℝ×Plane=>main P z.2) := by unfold main;fun_prop
  exact hm.add (continuous_fst.mul ((hv.fst.mul he.snd).sub (hv.snd.mul he.fst)))

theorem Good.edged (h : Good P) (hc : cone P p) (hp : p≠0) :
    ∀ᶠ z : ℝ×Plane in 𝓝 (0,p),0<z.1 → cone P z.2 → z.2≠(1,0) → 0<value P z := by
  rcases eq_or_ne p.2 0 with hy|hy
  · have hv:=axis P h.gap.1 hc hp hy
    have ht : Continuous (fun z : ℝ×Plane=>(P,z.2,extra P z.2)):=by have:=ce P;fun_prop
    filter_upwards [(ht.tendsto (0,p)).eventually (open_complete.eventually_mem hv)] with z hz he hh hn
    exact add_pos_of_nonneg_of_pos (h.nonneg hh) (mul_pos he ((hz.pass hh).resolve_right (fun e=>hn e.2)))
  have hv : 0<value P (0,p):=by simpa [value] using h.positive hc hy
  exact (cval.continuousAt.eventually_const_lt hv).mono (fun _ h _ _ _=>h)

theorem Good.strict (h : Good P) : robust P (E P) := by
  apply of_hot_jets h.weak
  intro δ hd
  have hv : ∀ᶠ e in 𝓝 (0:ℝ),∀ x∈validRim P δ,0<e → cone P x → x≠(1,0) → 0<value P (e,x) :=
    validRim_compact.eventually_forall_of_forall_eventually fun _ hx=>
      h.edged hx.1.1 (norm_pos_iff.mp (hd.trans_le hx.2.2))
  obtain ⟨e,he,hv⟩:=(eventually_mem_nhdsWithin.and (hv.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ))))).exists
  have hs {x : Plane} (hx : x≠0) : ContDiffAt ℝ 1 (lift P e) x :=
    (smooth P (den_spec P h.gap hx)).add ((sc P).contDiffAt.const_smul e)
  refine ⟨_,vert P h.gap.1 he,hs (by simp),fun x hx=>?_⟩
  have hn:=norm_pos_iff.mp (hd.trans_le hx.2.2)
  refine ⟨hs hn,?_⟩
  rcases eq_or_ne x (1,0) with rfl|hr
  · rw [peg_reaction];exact (vert P h.gap.1 he).corner h.gap.1
  left
  have hu:=hv _ hx he hx.1.1 hr
  unfold value at hu
  have hz:=den_spec P h.gap hn
  rw [←djet P hz h.h.ne'] at hu
  rw [lifted P hz]
  unfold wedge at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith only [hu]

end Chambers.Sct.Glide
