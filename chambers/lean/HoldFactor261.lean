import HoldRate261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Rich (w L R X D Box)
open Glide (K)
variable (P:Base) (r l:ℝ)
def factorU := (1+5*r^2-4*r*X P)/(P.d*(X P-r)^2)
def factorD := -(6*P.h*(X P-2*center P)+4*(2*P.b-P.a))/(4*P.a*P.d*(X P-center P)^2)
def ray := P.d*r-K P
def factorW := (r*ray P r+P.d*(1+r^2))/(ray P r)^2
theorem scaled_unit (hd:P.d≠0) (hl:X P≠l):
    slopeU P (aim P l)=factorU P l*unit P-P.first:=by
  have hv:factorU P l*unit P=(1+5*l^2-4*l*X P)*P.d*strength P l:=by
    rw [unit_eq hd];unfold factorU strength meter;field_simp
  rw [hv]
  obtain ⟨ha,hb,hc⟩:=laws P l hd hl
  have ht:=measure hd
  have hw: P.first=(P.a+3*P.b-P.h*X P)*P.d:=(div_eq_iff hd).mp ht
  unfold slopeU
  rw [hw,←Rich.X_eq P hd] at *
  linear_combination P.d*ha+2*X P*P.d*hb+5*P.d*hc

theorem scaled_disc (hd:P.d≠0) (ha:0<P.a) (hl:X P≠center P):
    slopeD P (aim P (center P))=factorD P*D P:=by
  let j:=center P
  have he:2*P.a*j=P.h:=mul_div_cancel₀ _ (mul_ne_zero two_ne_zero ha.ne')
  have hi:(aim P j).1= -D P/(4*P.a*P.d*(X P-j)^2):=by
    change (R P (X P)/(X P-j)^2-P.a)/P.d=_
    unfold R D;rw [←he];field_simp [ha.ne',sub_ne_zero.mpr (show X P≠j from hl)];ring
  have hc:(aim P j).2=(X P-2*j)*(aim P j).1:=by
    obtain ⟨hx,hy,_⟩:=laws P j hd hl
    rw [←Rich.X_eq P hd,←he] at hy
    apply mul_left_cancel₀ hd
    linear_combination hy+2*j*hx
  change slopeD P (aim P j)=_
  unfold slopeD factorD
  rw [hc,hi];unfold j;ring

theorem ray_ne (hd:P.d≠0) (hr:X P≠r):ray P r≠0:=by
  unfold ray;rw [←Rich.X_eq P hd,←mul_sub];exact mul_ne_zero hd (sub_ne_zero.mpr hr.symm)
theorem scaled_width (h:Box P r):slopeW P r (aim P r)=factorW P r*w P r:=by
  let B:=aim P r
  have hn:=ray_ne P r h.time.ne' (distinct h).2.1
  obtain ⟨hx,hy,hz⟩:=laws P r h.time.ne' (distinct h).2.1
  have he:ray P r*(B.1*r+B.2)= -(1+r^2)*w P r:=by
    have ht:=Rich.R_axis h.root
    unfold R at ht
    unfold ray B; linear_combination r^2*hx+r*hy+hz-ht
  have hv:ray P r*B.1= -2*P.a*r+P.h-P.d*(B.1*r+B.2):=by
    unfold ray B;linear_combination 2*r*hx+hy
  have ha:ray P r=L P r-2*w P r:=by unfold ray K L w;ring
  have ht:rho P r B=(1+r^2)/ray P r:=by
    unfold rho
    apply (div_eq_div_iff (add_pos h.axis h.width).ne' hn).mpr
    linear_combination -3*he+(1+r^2)*ha
  have h₁: -2*P.a*r+P.h-r*ray P r+(2*r-P.d)*(1+r^2)=r*w P r:=by
    rw [ha,scale_mark h.root];unfold L Rich.u w;ring
  change slopeW P r B=_
  unfold slopeW factorW
  rw [ht];field_simp
  linear_combination ray P r*hv-P.d*he+ray P r*h₁
end Chambers.Sct.Hold