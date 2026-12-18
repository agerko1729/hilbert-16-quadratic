import ShoalHeatSplit261
import ShoalJoint261

/-! There is no strong obstruction to decreasing A,
    even at simultaneous homoclinic and inner contacts. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
open ChamberTimeIntegral (Column jDir)
open ChamberEndpointVariation (outer)
variable {d:Site} {l r s:ℝ}
theorem conditioned (k:Peak v a) (ha:0<(decode v).α):∀ᶠ w in 𝓝 v,Wet w → High (decode w):=by
  filter_upwards [environment k,(at_alpha k.q k.well.mode.1).eventually_const_lt ha] with w h ha _ using (h ha.le).well
namespace Board
variable (p:Board v c)
def Meets (f:Coeff) (u:Site) (a:Site→Plane) (x s:ℝ):=
    ∃ᶠ w:Node in 𝓝 (x,v),(Outer a w.2 w.1 ∧ w.2∈room f u) ∧ 0≤s*p.gap w.2
theorem sides (k:Spread f u a v x):p.Meets f u a x 1 ∨ p.Meets f u a x (-1):=by
  apply frequently_or_distrib.mp
  refine k.some.mono fun w hw=>?_ 
  rcases le_total 0 (p.gap w.2) with he|he
  · left;exact ⟨hw,by simpa using he⟩
  right;exact ⟨hw,by simpa using he⟩
theorem shifts (k:Spread f u a v x) (hs:p.Meets f u a x s)
    (hd:0<s*fderiv ℝ p.gap v d):SidePush f u a v x {w | 0≤s*p.gap w} d:=by
  let H (z:Site×ℝ):=z.1+z.2 • d
  have he:H (v,0)=v:=by simp [H]
  have ha:AnalyticAt ℝ H (v,0):=by apply ContDiffAt.analyticAt;unfold H;fun_prop
  have hv:Tendsto H (𝓝 (v,0)) (𝓝 v):=by simpa only [he] using ha.continuousAt.tendsto
  let P (z:Site×ℝ):=s*p.gap (H z)
  have hp:AnalyticAt ℝ P (v,0):=by
    have hh:AnalyticAt ℝ p.gap (H (v,0)):=by rw [he];exact p.analytic
    exact analyticAt_const.mul (hh.comp ha)
  have ht:HasDerivAt (fun t:ℝ=>H (v,t)) d 0:=by
    simpa [H] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add v
  have hk:HasDerivAt (fun t:ℝ=>P (v,t)) _ 0:=
    (p.analytic.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ht he.symm).const_mul s
  refine ⟨by simp [p.zero],hs,?_⟩
  filter_upwards [gains hp (hk.deriv.symm ▸ hd),hv.eventually p.rails,hv.eventually (conditioned k.frame k.strong)]
    with z h₁ h₂ h₃ hg ht hs he
  have hz:=h₁ ht
  have hh: p.gap (H z)=0:=(p.exact_event h₂ (h₃ hs)).mp he
  simp only [P,hh,H,zero_smul,add_zero,mul_zero] at hz
  exact hz.not_ge hg

theorem negative (h:Floor f u v) (k:Spread f u a v x) (hi:circuit (F v)) (hs:p.Meets f u a x (-1))
    (hx:x∈Ioo l r) (hb:Burst a v l r) (X:Column) (hh:X.A<0) (he:outer c X<0)
    (hm:Outward v X) (ho:Opens a v (vector X) x l r):False:=by
  have ht:0<(-1)*fderiv ℝ p.gap v (vector X):=by rw [p.measure];linarith only [he]
  exact h.contradiction k hx hb (.inl hi) (d:=vector X) rfl hh (p.shifts k hs ht) ho (hm.frees k.frame.well)

theorem negative_side (h:Floor f u v) (k:Spread f u a v x):p.Meets f u a x (-1):=by
  have hp:=continuousAt_snd (p:=(x,v))
  exact (k.some.and_eventually (hp.eventually (p.room_neg h.bed h.shell'))).mono
    fun _ hh=>⟨hh.1,by simpa using (hh.2 hh.1.2).le⟩
theorem direct {c:Knot v} (p:Board v c) (h:Floor f u v) (k:Spread f u a v x) (hi:circuit (F v)) (hx:x∈Ioo l r)
    (hb:Burst a v l r) (hj:0<outer c jDir) (hp:∃ t∈Ioo l r,0<D a (t,v)):False:=by
  let X (δ:ℝ):Column:=⟨-δ,0,-1⟩
  have hc:Continuous (vector ∘ X):=by unfold X vector comp;fun_prop
  have ht:Continuous (fun t:ℝ=>fderiv ℝ p.gap v (vector (X t))):=(fderiv ℝ p.gap v).continuous.comp hc
  have hz:vector (X 0)= -vector jDir:=by simp [X,vector,jDir]
  have ho:fderiv ℝ p.gap v (vector (X 0))<0:=by rw [hz,map_neg,p.measure];exact neg_neg_of_pos hj
  have hd:Outward v (X 0):=fun _ _ _=>by simp [changeR,X]
  obtain ⟨t,ht,ho,hd⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),0<t from eventually_mem_nhdsWithin).and
    (((ht.continuousAt.eventually_lt_const ho).and (outward_near hc.continuousAt k.frame.well hd)).filter_mono nhdsWithin_le_nhds)).exists
  exact p.negative h k hi (p.negative_side h k) hx hb (X t) (neg_neg_of_pos ht) ((p.measure _).symm.trans_lt ho) hd (.inl hp)
end Board
theorem Floor.forbid (h:Floor f u v) (k:Spread f u a v x) (hi:circuit (F v)):False:=by
  obtain ⟨l,r,hx,hb⟩:=k.ends
  rcases opens_or_unit k hx with hh|he
  · obtain ⟨c,p,hj,_⟩:=event h.bed h.shell' hi
    exact p.direct h k hi hx hb (by rw [←p.measure];exact hj) hh
  obtain ⟨G,hG,hr⟩:=k.hit.ray.orbit k.frame.eval k.hit.fix
  have hn:=he.2
  rw [dr_eq (k.frame.at_hit k.hit).differentiableAt,Confinement.delta_eq k.hit.ray k.frame.eval,sub_eq_zero] at hn
  have hx:launch (a v) x∈G:=(show launch (a v) x∈G∩markRay (a v) from hG.symm ▸ mem_singleton _).1
  have hw:=k.frame.well
  obtain ⟨m,hm,hc⟩:=hw.curl hi
  obtain ⟨z⟩:=hm.curve hw hc
  obtain ⟨c,y,hh,_,hu⟩:=ChamberEndpointVariation.path hw.mode k.frame.eval (k.frame.tr_neg k.strong)
    k.frame.height (k.frame.surrounds _ hr.periodic) hr hn z
  obtain ⟨p⟩:=make hm hw hh hu.2.1
  have hs:=p.negative_side h k
  obtain ⟨X,hA,h₁,h₂,h₃⟩:=pressure hw hu
  obtain ⟨l,r,hx',hb⟩:=k.ends
  exact p.negative h k hi hs hx' hb X hA h₂ h₃ (.inr (Slide.transfer y k.frame k.hit hx hr hn h₁))

theorem Floor.weak (h:Floor f u v):(decode v).α=0:=by
  by_contra he
  have ha:=lt_of_le_of_ne (h.bed.well h.shell').bound.2.2.1 (Ne.symm he)
  obtain ⟨a,x,hk,hd⟩:=h.bed.survives h.shell' ha
  by_cases hh:circuit (F v)
  · exact h.forbid hk hh
  exact h.plain hk hh


end Chambers.Sct.Jump.Shoal
