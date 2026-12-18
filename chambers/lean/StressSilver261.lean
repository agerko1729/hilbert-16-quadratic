import StressFaces261
/-! Uniform logarithmic estimates for the four
barriers on the inward path. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
open Bench (bias)
variable {P : Par} {K : Set Par} {s : Diff}
def silver (P : Par) := W₀ P*gap P*landing P
def sRate (P : Par) (s : Diff) :=
  (w' P s*gap P+W₀ P*g' P s)*landing P+W₀ P*gap P*y' P s
theorem sCont : Continuous silver := (cont_rad.mul cont_gap).mul cont_seat
theorem sChange : HasDerivAt (fun t=>silver (line P s t)) (sRate P s) 0 := by
  exact vary_prod _ _ (F:=fun p=>W₀ p*gap p) (G:=landing) (vary_prod _ _ (vary_width ..) (vary_gap ..)) (vary_seat ..)
theorem sPos (w : Panel P) : 0<silver P :=
  mul_pos (mul_pos w.toLobe.wp (sub_pos.mpr w.definite)) w.seat
theorem Box.valid_in (h : Box P) (ha : 0<P.a) (hd : P.d<0) (hv : 0<silver P) : mild false P := by
  have he:=pos_of_mul_pos_left hv h.seat
  have hy:=pos_of_mul_pos_right hv he.le
  have hh : 0<bronze P:=by unfold bronze;rw [mul_assoc];exact mul_pos ha he
  have w:=h.valid hh
  exact ⟨w,h.other_neg (.inl hd),hy,h.lit w,hd⟩

def lift (P : Par) := 2*((price P-1)/P.d)
def angFactor (P : Par) :=
  -(gap P*g' P (sail P)+N P*(3*price P*(P.a+4)+drift P (sail P)))/(gap P^2+N P^2)
theorem Box.lift_cont (h : Box P) (hd : P.d<0) : ContinuousAt lift P := by
  have hp:=h.price_cont hd
  unfold lift
  exact continuousAt_const.mul ((hp.sub continuousAt_const).div cont_trace.continuousAt hd.ne)
theorem Box.den (h : Box P) (hd : P.d<0) : 0<gap P^2+N P^2 := by
  rcases h.angle.eq_or_lt with ht|ht
  · obtain ⟨ha,hb⟩:=h.angular (h.other_neg (.inl hd)) ht.symm
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hb (sub_pos.mpr ha)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (sq_nonneg _)
theorem Box.angular_rate (h : Box P) (hd : P.d<0) :
    -g' P (sail P)=gap P*angFactor P := by
  unfold angFactor
  rw [←mul_div_assoc,eq_div_iff (h.den hd).ne']
  linear_combination -N P*h.change_gap hd
theorem Box.triple (h : Box P) (hd : P.d<0) :
    ContinuousAt angFactor P ∧ ContinuousAt (fun p=> -w' p (sail p)) P ∧
    ContinuousAt (fun p=> -y' p (sail p)) P := by
  have hh:=(h.root_pos (h.other_neg (.inl hd))).ne'
  have hc:=h.sail_cont hd
  have hg:=speed_cont (s:=sail P) hh
  have ht : ContinuousAt (fun p=>(p,sail p)) P := continuousAt_id.prodMk hc
  have hw := (hg.2.2.1.comp (f:=fun p=>(p,sail p)) ht).neg
  have hy := (hg.2.2.2.comp (f:=fun p=>(p,sail p)) ht).neg
  have hf : ContinuousAt (fun p=>g' p (sail p)) P := hg.2.1.comp (f:=fun p=>(p,sail p)) ht
  refine ⟨?_,hw,hy⟩
  have hN : Continuous N:=by unfold N Bench.lamp mid d bias a SecWeak.A x u r v;fun_prop
  have hv : ContinuousAt (fun p=>drift p (sail p)) P := by
    unfold drift Bench.lamp mid r' root Diff.B Diff.C Diff.H Diff.W d bias a SecWeak.A x u r v at *
    fun_prop (disch:=assumption)
  have hn:=(h.den hd).ne'
  have hu:=h.price_cont hd
  have ha:=cont_a
  have hgap:=cont_gap
  unfold angFactor;fun_prop (disch:=assumption)
theorem aBound (hK : IsCompact K) (h : ∀p∈K,Box p ∧ p.d<0) :
    Bound K a (fun p=> -a' p (sail p)) := by
  apply bounded_factor (F:=lift) hK
    (fun _ hp=>((h _ hp).1.lift_cont (h _ hp).2).continuousWithinAt) (fun _ hp=>(h _ hp).1.up)
  intro p hp
  unfold a' lift;rw [(h _ hp).1.torque (h _ hp).2];ring
theorem sBound (hK : IsCompact K) (h : ∀p∈K,Box p ∧ p.d<0 ∧ 0<p.a) :
    Bound K silver (fun p=> -sRate p (sail p)) := by
  have hg (p) (hp : p∈K) := (h p hp).1.triple (h _ hp).2.1
  have h₁:=bound hK cont_rad.continuousOn (fun _ hp=>(hg _ hp).2.1.continuousWithinAt)
    (fun _ hp=>(h _ hp).1.width) (fun _ hp=>(h _ hp).1.opens_radial (h _ hp).2.1 (h _ hp).2.2)
  have h₂:=bounded_factor hK (fun _ hp=>(hg _ hp).1.continuousWithinAt)
    (fun _ hp=>(h _ hp).1.angle) (fun _ hp=>(h _ hp).1.angular_rate (h _ hp).2.1)
  have h₃:=bound hK cont_seat.continuousOn (fun _ hp=>(hg _ hp).2.2.continuousWithinAt)
    (fun _ hp=>(h _ hp).1.seat) (fun _ hp=>(h _ hp).1.opens_saddle (h _ hp).2.1 (h _ hp).2.2)
  obtain ⟨c,hc⟩:=(h₁.prod h₂ (fun _ hp=>(h _ hp).1.width) (fun _ hp=>(h _ hp).1.angle)).prod h₃
    (fun _ hp=>mul_nonneg (h _ hp).1.width (h _ hp).1.angle) (fun _ hp=>(h _ hp).1.seat)
  refine ⟨c,fun p hp=>?_⟩
  unfold silver sRate
  linarith only [hc _ hp]
end Chambers.Fence.Crowd.Stress
