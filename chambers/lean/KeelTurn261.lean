import KeelPrice261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal.Keel
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}

open ChamberKeel (Z)
open Inlet.Basin (leave mild)
variable {p:Params}
def tap (p:Params) (y:ℝ):=p.t^2*((p.A-1)*(1+p.q)*y-p.q*p.A)/y^2
def share (p:Params) (y:ℝ):=p.α/(p.A+y)
theorem vertex (h:High p) (hy:0<y):
    p.R (-y)=(p.A+y)*(p.β-(1-y)*(p.C+share p y+tap p y)):=by
  have ha:=h.mode.1
  have hq:=h.mode.2.2.1
  unfold tap share Params.α Params.β Params.R Params.t Params.xNull
  field_simp
  ring
def slack (p:Params) (y:ℝ):=p.t^2*(2*p.q*p.A-(p.A*(1+2*p.q)-(1+p.q))*y)-
  y^3*(p.C+(p.A+1)/(p.A+y)*share p y)
theorem mass_id (h:High p) (hy:0<y):
    mass p y=y^3*p.R (-y)/(p.A+y)-(p.A+y)*slack p y:=by
  have ha:=h.mode.1
  have hq:=h.mode.2.2.1
  unfold mass slack share Params.α Params.R Params.xNull c₁ c₂ Params.t
  field_simp
  ring
theorem loose (h:High p) (hs:2≤p.A) (hl:leave p) (hm:mild p)
    (hy:0<y) (hh:y≤Z p) (he:p.R (-y)≤0):0<slack p y:=by
  have ha:=h.mode.1
  have hq:=h.mode.2.2.1
  have hC:=h.mode.2.1
  have hp:0<p.t:=by unfold Params.t;positivity
  have ht:=sq_pos_of_pos hp
  have hz:0≤p.α:=h.bound.2.2.1
  have hg:=h.bound.1.2.2.2
  have hd:=sq_pos_of_pos hy
  have hb:0<p.β:=(mul_pos (add_pos one_pos ha) hg).trans_le h.bound.2.2.2
  have h₁:y*(1+3*p.q)≤2*p.q:=(le_div_iff₀ (by positivity)).mp hh
  have hy':y<1:=by nlinarith only [h₁,hq,hy,h.bound.1.2.1]
  have h₂:tap p y*y^2≤p.t^2*p.q*p.A:=by
    unfold tap;rw [div_mul_cancel₀ _ hd.ne']
    have hi:(p.A-1)*(1+p.q)*y-p.q*p.A≤p.q*p.A:=by
      linarith only [mul_le_mul_of_nonneg_right h₁ ha.le,mul_pos (mul_pos hq hy) ha,hy,mul_pos hq hy]
    linarith only [mul_le_mul_of_nonneg_left hi ht.le]
  have h₃:p.β≤p.C+share p y+tap p y:=by
    rw [vertex h hy] at he
    have hr:=sub_nonpos.mp (nonpos_of_mul_nonpos_right he (add_pos ha hy))
    have hu:=pos_of_mul_pos_right (hb.trans_le hr) (sub_nonneg.mpr hy'.le)
    linarith only [hr,mul_pos hy hu]
  have h₄:share p y≤p.α/p.A:=div_le_div_of_nonneg_left hz ha (by linarith only [hy])
  have hi:p.C≤p.θ:=by
    have hk:0<p.k:=sub_pos.mpr h.mode.2.2.2
    unfold Params.θ
    apply le_add_of_nonneg_right;positivity
  have hu:p.α/p.A<p.β-(1+p.A)*p.θ:=(div_lt_iff₀ ha).mpr (by rw [mul_comm];exact hl)
  have h₅:p.C*y^2≤p.t^2*p.q:=by
    apply le_of_mul_le_mul_right _ ha
    linarith only [h₂,mul_le_mul_of_nonneg_right (show p.C*p.A≤tap p y by
      linarith only [hu,h₄,h₃,hi,mul_le_mul_of_nonneg_right hi ha.le]) hd.le]
  have h₆:share p y*y^2≤p.t^2*p.q*(1+p.A):=by
    have hi:p.α/p.A<p.β/2:=(div_lt_iff₀ ha).mpr (by unfold mild at hm;linarith only [hm])
    have hr:share p y≤p.C+tap p y:=by linarith only [hi,h₄,h₃]
    linarith only [h₂,h₅,mul_le_mul_of_nonneg_right hr hd.le]
  have h₇:(p.A+1)/(p.A+y)*(1+p.A)≤p.A+5/2:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [hs,mul_pos ha hy,hy]
  have h₈:y^2*(p.C+(p.A+1)/(p.A+y)*share p y)≤p.t^2*p.q*(p.A+7/2):=by
    linarith only [h₅,mul_le_mul_of_nonneg_left h₆ (show 0≤(p.A+1)/(p.A+y) by positivity),
      mul_le_mul_of_nonneg_left h₇ (mul_pos ht hq).le]
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left h₈ hy.le,mul_le_mul_of_nonneg_left h₁ (mul_pos ht ha).le,
    mul_pos (mul_pos ht hy) (show 0<1-5*p.q/2 by linarith only [h.bound.1.2.1])]
theorem beyond (h:High (decode v)) (hw:Wet v) (hs:2≤v.2.1) (hl:leave (decode v)) (hm:mild (decode v)):
    ∃ y,Z (decode v)<y ∧ (decode v).R (-y)<0:=by
  obtain ⟨t,ht⟩:=h.turn
  obtain ⟨x,hx,h₁⟩:=hw
  have hh:(decode v).R (- -t)<0:=by rw [neg_neg];exact (ht.floor hx).trans_lt h₁
  have hy:=neg_pos.mpr ht.window.2
  refine ⟨-t,?_,hh⟩
  by_contra! he
  have hu:=loose h hs hl hm hy he hh.le
  have hz:=ht.eq
  rw [mass_id h hy] at hz
  have ha:=add_pos h.mode.1 hy
  exact (sub_neg.mpr ((div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (pow_pos hy 3) hh) ha).trans (mul_pos ha hu))).ne hz

end Chambers.Sct.Jump.Shoal.Keel
