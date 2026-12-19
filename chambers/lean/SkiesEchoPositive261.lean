import SkiesEchoForce261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wave.Echo
open Chambers.Affine Trine Wheel
variable {p C R:ℝ} {x y:Box}
def gain (p:ℝ) (x:Box):=p-1/a x-1/b x
theorem lift (h:Base p x):L p x=t p x*(gain p x+1/c x)-1:=by
  unfold L gain S V;field_simp [h.ap.ne',h.gap.ne',h.cp.ne'];ring
theorem gain_eq (h:Base p x):gain p x*(a x*b x)=B p x:=by
  unfold gain B;field_simp [h.ap.ne',h.gap.ne'];ring
theorem horizon (h:Base p x) (ht:0<t p x) (hs:0≤L p x):a x+b x<c x ∧ 1<t p x*(p-1/b x):=by
  rw [lift h] at hs
  have hk:gain p x+1/c x<k p:=by
    have hw:=one_div_lt_one_div_of_lt zero_lt_one h.side
    rw [div_one] at hw
    unfold gain k;linarith only [hw,one_div_pos.mpr h.ap,one_div_pos.mpr h.gap]
  have hv:=h.aligned
  have hh:a x+b x<c x:=by
    apply lt_of_mul_lt_mul_left _ h.kp.le
    have hp:=mul_lt_mul_of_pos_left hk ht
    unfold T r k at *
    linarith only [hs,hv,hp,ht]
  have hu:=one_div_lt_one_div_of_lt h.ap ((lt_add_of_pos_right _ h.gap).trans hh)
  unfold gain at hs
  exact ⟨hh,by linarith only [hs,mul_lt_mul_of_pos_left hu ht]⟩
theorem width (h:Base p x) (ht:0<t p x) (hs:0≤L p x):0<B p x:=by
  have ha:=horizon h ht hs
  have he:=h.aligned
  have hk:t p x<c x:=by
    apply lt_of_mul_lt_mul_left _ h.rp.le
    have hd:=mul_lt_mul_of_pos_left ha.1 h.kp
    have hv:0<k p*a x+k p*b x:=add_pos (mul_pos h.kp h.ap) (mul_pos h.kp h.gap)
    unfold r k T at *
    linarith only [he,hv,h.side,mul_pos h.power h.cp]
  rw [lift h] at hs
  have hd:0<gain p x:=by
    apply pos_of_mul_pos_right _ ht.le
    have hh:t p x*(1/c x)<1:=by rw [mul_one_div];exact (div_lt_one h.cp).mpr hk
    linarith only [hs,hh]
  rw [←gain_eq h];exact mul_pos hd (mul_pos h.ap h.gap)
theorem prepare (h:Base p x) (ht:0<t p x) (hl:t p x≤1) (hs:0≤L p x):Force p x:=by
  refine ⟨⟨h,ht,width h ht hs⟩,?_,hs⟩
  have hh:1<t p x*p:=lt_trans (horizon h ht hs).2 (mul_lt_mul_of_pos_left (sub_lt_self _ (one_div_pos.mpr h.gap)) ht)
  linarith only [hh,mul_le_mul_of_nonneg_right hl h.power.le]
namespace Force
variable (h:Force p x)
include h
theorem kc:2<k p*c x:=by
  have he:=mul_lt_mul_of_pos_left h.side h.kp
  unfold k at he ⊢;linarith only [he,h.heavy]
theorem tp':3<τ p:=by unfold τ k;linarith only [h.heavy]
theorem bp:0<β p x:=mul_pos (mul_pos h.kp (add_pos h.ap h.time)) (by linarith only [h.taper,h.time])
theorem np':0<ν p x:=add_pos (mul_pos (mul_pos h.kp h.ap) h.cp) (by linarith only [h.time])
theorem jump:4<p*b x+p*t p x:=by
  have ht:1<t p x*(p-1/b x):=(horizon h.toBase h.time h.sign).2
  have hu:1<p*t p x:=by linarith only [ht,mul_pos h.time (one_div_pos.mpr h.gap)]
  have he:p*b x < p*t p x*(p*b x-1):=by
    have hv:=mul_lt_mul_of_pos_left ht (mul_pos h.power h.gap)
    convert hv using 1 <;> field_simp [h.gap.ne']
  by_contra! hh
  have hd:=mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h.lower.le)
  nlinarith only [hd,he,sq_nonneg (p*b x-2)]
theorem strong: -k p*b x<Q p x:=by
  have he:=h.aligned
  unfold Q k r at *
  linarith only [he,h.jump,h.lower,h.time,h.gap]
theorem α:0<τ p*ν p x+3*Q p x:=by
  have hh:k p*b x<ν p x:=by
    unfold ν
    linarith only [mul_lt_mul_of_pos_left h.outer h.kp,mul_lt_mul_of_pos_left h.side (mul_pos h.kp h.ap),h.time]
  linarith only [mul_lt_mul_of_pos_right h.tp' h.np',hh,h.strong]
theorem fast:0<dt p x:=by
  have he:0<τ p*ν p x+2*Q p x:=by linarith only [h.α,mul_pos h.tp h.np']
  unfold dt δ;linarith only [mul_pos he h.time]
end Force
end Chambers.Skies.Median.Coast.Wave.Echo