import BeaconCurve261
open Set Filter Function MeasureTheory FourCycles
open ChamberPressure ChamberLoopBarrier ChamberNegativeRank
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Beacon
open ChamberNegativeAction (Range)
variable {f g:Branch} {p:Params} {q y x l u A h e s t:ℝ} {w:ℝ→ℝ}
variable {R L n:ℝ} {F:ℝ→ℝ}
def Trend (w:ℝ→ℝ) (l L n:ℝ):=∃ (k:ℝ→ℝ) (b:ℝ),
  (∀y>0,w y=w l+(y-l)*k y) ∧ Arc 0 k L n b
theorem Rise.trend (h₁:Rise w) (hl:0<l) (hL:0<L) (hn:L<n):Trend w l L n:=by
  obtain ⟨b,hb⟩:=(h₁.incline hl).draw le_rfl hL hn
  exact ⟨_,b,fun y _=>by linarith only [identity w l y],hb⟩
theorem Trend.mix (h₁:Trend w l L n) (h₂:Trend F l L n) (hs:0<s) (ht:0≤t):
    Trend (fun y=>s*w y+t*F y) l L n:=by
  obtain ⟨a,b,ha,hb⟩:=h₁
  obtain ⟨c,d,hc,hd⟩:=h₂
  refine ⟨fun y=>s*a y+t*c y,s*b+t*d,fun y hy=>?_,add_neg_of_neg_of_nonpos
    (mul_neg_of_pos_of_neg hs hb.tilt) (mul_nonpos_of_nonneg_of_nonpos ht hd.tilt.le),?_,?_,?_,?_⟩
  · linear_combination s*ha y hy+t*hc y hy
  · linear_combination s*hb.endAt+t*hd.endAt
  · intro y hy
    linarith only [mul_lt_mul_of_pos_left (hb.left _ hy) hs,mul_le_mul_of_nonneg_left (hd.left _ hy).le ht]
  · intro y hy
    linarith only [mul_lt_mul_of_pos_left (hb.mid _ hy) hs,mul_le_mul_of_nonneg_left (hd.mid _ hy).le ht]
  intro y hy
  linarith only [mul_lt_mul_of_pos_left (hb.right _ hy) hs,mul_le_mul_of_nonneg_left (hd.right _ hy).le ht]
def Decay (R:ℝ) (w:ℝ→ℝ):Prop:=Curve R w ∧ ∀y>R,0<w y
theorem Decay.mul (h₁:Decay R w) (h₂:Decay R F) (hR:0≤R):Decay R (w*F):=by
  have a (y) (hy:0<y):HasDerivAt w (deriv w y) y:=(h₁.1.fit y hy).differentiableAt.hasDerivAt
  have b (y) (hy:0<y):HasDerivAt F (deriv F y) y:=(h₂.1.fit y hy).differentiableAt.hasDerivAt
  have c (y) (hy:0<y):deriv (w*F) y=deriv w y*F y+w y*deriv F y:=((a y hy).mul (b y hy)).deriv
  refine ⟨⟨fun _ hy=>(h₁.1.fit _ hy).mul (h₂.1.fit _ hy),fun y hy=>?_,fun y hy=>?_⟩,
    fun y hy=>mul_pos (h₁.2 _ hy) (h₂.2 _ hy)⟩
  · rw [c _ (hR.trans_lt hy)]
    exact add_neg (mul_neg_of_neg_of_pos (h₁.1.d _ hy) (h₂.2 _ hy)) (mul_neg_of_pos_of_neg (h₁.2 _ hy) (h₂.1.d _ hy))
  have hz:=hR.trans_lt hy
  have he:deriv (w*F)=ᶠ[𝓝 y] fun t=>deriv w t*F t+w t*deriv F t:=(eventually_gt_nhds hz).mono c
  have hd:=(((h₁.1.fit y hz).deriv.differentiableAt.hasDerivAt.fun_mul (b y hz)).fun_add
    ((a y hz).fun_mul (h₂.1.fit y hz).deriv.differentiableAt.hasDerivAt))
  rw [he.deriv_eq,hd.deriv]
  linarith only [mul_pos (h₁.1.dd _ hy) (h₂.2 _ hy),mul_pos (h₁.2 _ hy) (h₂.1.dd _ hy),
    mul_pos_of_neg_of_neg (h₁.1.d _ hy) (h₂.1.d _ hy)]
theorem Decay.sum (h₁:Decay R w) (h₂:Decay R F) (hR:0≤R) (hs:0<s):
    Decay R (fun y=>w y+s*F y):=by
  have hd (n:ℕ) (y) (hy:R<y):step (fun y=>w y+s*F y) n y=step w n y+s*step F n y:=by
    simpa only [one_mul] using step_pair (s:=1) (t:=s) h₁.1.fit h₂.1.fit n (hR.trans_lt hy)
  refine ⟨⟨fun _ hy=>(h₁.1.fit _ hy).add (analyticAt_const.mul (h₂.1.fit _ hy)),fun y hy=>?_,fun y hy=>?_⟩,
    fun y hy=>add_pos (h₁.2 _ hy) (mul_pos hs (h₂.2 _ hy))⟩
  · exact (hd 1 _ hy).trans_lt (add_neg (h₁.1.d _ hy) (mul_neg_of_pos_of_neg hs (h₂.1.d _ hy)))
  exact (add_pos (h₁.1.dd _ hy) (mul_pos hs (h₂.1.dd _ hy))).trans_eq (hd 2 _ hy).symm

end Chambers.Rock.Beacon
