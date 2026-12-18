import CoveSpeed261

/-! The saddle is at transformed ordinate one.
    Its homoclinic arcs stay below it in the
    original horizontal projection. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Cove
open FourCycles
variable {v:Site} {m:Plane} {p:Params} {z:ℝ}
variable {b:Plane} {j t:ℝ}
namespace Chart
variable (h:Chart b)
include h
theorem equilibrium (he:(plan b).field.eval m=0) (hy:A b<m.2):
    coordX b m<1 ∧ Z b m=1 ∧ G b m=K b-ChamberAffineSmall.P b.1 1:=by
  have hh:HasDerivAt (fun _ :ℝ=>m) ((plan b).field.eval m) 0:=by rw [he];exact hasDerivAt_const ..
  have hr:=h.rates hh
  have hx:runX b (coordX b m) (coordY b m)=0:=(mul_eq_zero.mp (hr.1.unique (hasDerivAt_const ..))).resolve_left h.wp.ne'
  have hw:runY b (coordX b m) (coordY b m)=0:=(mul_eq_zero.mp (hr.2.unique (hasDerivAt_const ..))).resolve_left h.wp.ne'
  have hl:=h.whereY m
  have ha:coordX b m<r b*coordY b m:=by
    apply lt_of_mul_lt_mul_left _ h.pp.le
    unfold P at hl ⊢;linarith only [hl,hy]
  have hn:coordY b m≠0:=by
    intro e
    simp [runY,e] at hw
    rw [e,mul_zero] at ha
    rcases hw with he|he <;> linarith only [he,ha]
  have he:1-coordX b m-a b*coordY b m=0:=(mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr hn)
  have hn:0<coordY b m:=pos_of_mul_pos_right (by linarith only [he,ha]) (add_pos h.rp h.ap).le
  have hx:coordX b m<1:=by linarith only [he,mul_pos h.ap hn]
  have hz:Z b m=1:=by unfold Z;rw [div_eq_iff (sub_pos.mpr hx).ne'];linarith only [he]
  have hw:= (h.motion hh hx (h.pos.trans hy)).1.unique (hasDerivAt_const ..)
  have hl:left b m=0:=(mul_eq_zero.mp hw).resolve_left (h.scaled hx (h.pos.trans hy)).ne'
  unfold left ChamberAffineMotion.X at hl
  rw [hz] at hl;exact ⟨hx,hz,by linarith only [hl]⟩
end Chart

abbrev Link (b:Plane):=ChamberRight.Homoclinic (plan b)
def top {b:Plane} (c:Link b):Plane:=((plan b).xNull (A b+c.h),A b+c.h)
def level {b:Plane} (c:Link b) (t:ℝ):=(c.z t).2
def height {b:Plane} (c:Link b):=Z b ∘ c.z
def pulse {b:Plane} (c:Link b):=G b ∘ c.z
variable (c:Link b)
theorem later:Tendsto c.z atTop (𝓝 (top c)):=by simpa [top,plan] using c.stop 1 (by norm_num)
theorem earlier:Tendsto c.z atBot (𝓝 (top c)):=by
  simpa [top,plan,comp_def] using (c.stop (-1) (by norm_num)).comp tendsto_neg_atBot_atTop
theorem ascent (hj:j^2=1):StrictMonoOn (fun t:ℝ=>level c (j*t)) (Ici 0):=by
  have hd (t:ℝ):HasDerivAt (fun t:ℝ=>level c (j*t)) (j*((plan b).field.eval (c.z (j*t))).2) t:=by
    have he:HasDerivAt (level c) ((plan b).field.eval (c.z (j*t))).2 (j*t):=(c.ode _).snd
    exact (he.comp t ((hasDerivAt_id' t).const_mul j)).congr_deriv (by ring)
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (fun t _=>(hd t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ici] at ht
  rw [(hd t).deriv];exact c.advance j t hj ht
theorem below (t:ℝ):level c t∈Ioo 0 (top c).2:=by
  have low:0<level c 0:=by unfold level;rw [c.turn];exact sub_pos.mpr c.positive
  have aux (j s:ℝ) (hj:j^2=1) (hs:0≤s):level c (j*s)∈Ioo 0 (top c).2:=by
    have hm:=ascent c hj
    have hl:=hm.monotoneOn (show 0≤(0:ℝ) from le_rfl) hs hs
    simp only [mul_zero] at hl
    have hp:=lt_add_one s
    have hi:level c (j*(s+1))≤(top c).2:=ge_of_tendsto (c.stop j hj).snd_nhds
      ((eventually_ge_atTop (s+1)).mono fun _ he=>hm.monotoneOn (hs.trans hp.le) ((hs.trans hp.le).trans he) he)
    exact ⟨low.trans_le hl,(hm hs (hs.trans hp.le) hp).trans_le hi⟩
  rcases le_total 0 t with h|h
  · simpa using aux 1 t (by norm_num) h
  simpa using aux (-1) (-t) (by norm_num) (neg_nonneg.mpr h)

variable (h:Chart b)
include h
theorem end_side:coordX b (top c)<1 ∧ Z b (top c)=1 ∧ G b (top c)=K b-ChamberAffineSmall.P b.1 1:=by
  apply h.equilibrium _ (lt_add_of_pos_right _ c.top)
  have ha:0<(plan b).A:=h.pos
  change (plan b).field.eval ((plan b).xNull ((plan b).A+c.h),(plan b).A+c.h)=0
  rw [Params.field_nullcline _ (add_pos ha c.top).ne',c.saddle];rfl
theorem xsmall (t:ℝ):coordX b (c.z t)<1:=by
  by_contra! he
  have hc:Continuous (coordX b):=by unfold coordX U V;fun_prop
  obtain ⟨s,hs,hs'⟩:=((eventually_gt_atTop t).and (((hc.tendsto _).comp (later c)).eventually_lt_const (end_side c h).1)).exists
  let F(u:ℝ):=coordX b (c.z u)-1
  have hd (u:ℝ):HasDerivAt F (W b*runX b (coordX b (c.z u)) (coordY b (c.z u))) u:=
    (h.rates (c.ode u)).1.sub_const 1
  have hh:0<F s:=by
    apply Excursion.upcross hs (fun u _=>(hd u).differentiableAt) _ (sub_nonneg.mpr he)
    intro u _ hu
    have he:coordX b (c.z u)=1:=sub_eq_zero.mp hu
    have hn:coordY b (c.z u)≠0:=by
      intro e
      have hh:=h.whereY (c.z u)
      rw [he,e] at hh
      have hp:0<(c.z u).2:=(below c u).1
      linarith only [hh,hp,h.1.width]
    rw [(hd u).deriv,he,runX]
    linarith only [mul_pos h.wp (mul_pos h.ap (sq_pos_of_ne_zero hn))]
  exact hs'.not_gt (sub_pos.mp hh)
end Chambers.Sct.Jump.Shoal.Cove
