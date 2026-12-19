import PorticoRadial261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
variable {A:ℝ}
def signal (u:Data) (x:ℝ):=(b u-1)/2-d u-score u*x
set_option maxHeartbeats 2400000 in
lemma edge' (he:u=radial A x t y):
    ang (model u) (t*P u x-x*P u t,P u x-P u t)= -A*(x-t)^3*signal u y*P u x*P u t:=by
  have hj:t*P u x-x*P u t=(x-t)*(a u*t*x-c u):=by unfold P;ring
  have hk:P u x-P u t=(x-t)*(a u*(x+t)+b u):=by unfold P;ring
  rw [hj,hk,show ((x-t)*(a u*t*x-c u),(x-t)*(a u*(x+t)+b u))=(x-t) • (a u*t*x-c u,a u*(x+t)+b u) from rfl,
      Sector.scale_a,he]
  suffices h:ang (model (radial A x t y)) (A*t*x-c (radial A x t y),A*(x+t)+b (radial A x t y))=
      -A*signal (radial A x t y) y*P (radial A x t y) x*P (radial A x t y) t by
    rw [show a (radial A x t y)=A from rfl,h];ring
  simp [ang,hom,model,signal,score,P,a,b,c,d,radial];ring
lemma knot_ne (hn:P u x≠0):knot u x≠0:=fun he=>one_div_ne_zero hn (congrArg Prod.snd he)
lemma knots (ha:x≠t) (hx:P u x≠0) (ht:P u t≠0):knot u x≠knot u t:=by
  intro he
  apply ha
  have hi (z:ℝ) (hn:P u z≠0):(knot u z).1/(knot u z).2=z:=by unfold knot;field_simp
  rw [←hi x hx,he,hi t ht]
lemma edge (he:u=radial A x t y) (hx:P u x≠0) (ht:P u t≠0):
    (P u x*P u t)^2*Hinge.atEdge (model u) (knot u x) (knot u t)=A*(x-t)^3*signal u y:=by
  have h₁:H u x=0:=by rw [he,radial_poly];ring
  have h₂:H u t=0:=by rw [he,radial_poly];ring
  rw [Hinge.secant (stationary h₁ hx) (stationary h₂ ht)]
  apply mul_left_cancel₀ (mul_ne_zero hx ht)
  have hi:(P u x*P u t) • (knot u t-knot u x)=(t*P u x-x*P u t,P u x-P u t):=by
    ext <;>simp [knot] <;>field_simp <;>ring
  have hv:=edge' he
  rw [←hi,Sector.scale_a] at hv
  linear_combination -hv
lemma Three.warm (h:Three u x t y) (ha:0<a u) (hs:0<score u)
    (he:vel (model u) p=0) (hn:p≠0) (hh:Hinge.Fair (model u) 0 p):0<p.2:=by
  have hx:=pos_of_mul_pos_right h.2.2.2.1 ha.le
  have ht:=neg_of_mul_neg_right h.2.2.2.2.1 ha.le
  have hy:=pos_of_mul_pos_right h.2.2.2.2.2 ha.le
  obtain ⟨s,hk,rfl,_⟩:=locate he (fun hi=>hn (no_flat ha.ne' he (trace.trans hi)))
  rcases h.roots hk with rfl|rfl|rfl
  · exact one_div_pos.mpr hx
  · have hm (l r:ℝ) (hl:P u l≠0) (hd:s≠l) (hu:u=radial (a u) s l r):
        0<a u*(s-l)^3*signal u r:=by
      have hb:H u l=0:=by rw [hu,radial_poly];ring
      rw [←edge hu ht.ne hl]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero ht.ne hl)) (hh _ (stationary hb hl) (knots hd.symm hl ht.ne) (knot_ne hl))
    have hw:=hm x y hx.ne' h.1.ne' (h.2.2.1.trans (by unfold radial;ext <;>dsimp <;>ring))
    have hv:=hm y x hy.ne' h.2.1.ne (h.2.2.1.trans (by unfold radial;ext <;>dsimp <;>ring))
    have hd:=pos_of_mul_pos_right hw (mul_nonneg ha.le (pow_nonneg (sub_nonneg.mpr h.1.le) _))
    have hg:=neg_of_mul_pos_right hv (mul_nonpos_of_nonneg_of_nonpos ha.le ((by decide:Odd (3:ℕ)).pow_nonpos (sub_nonpos.mpr h.2.1.le)))
    unfold signal at hd hg
    linarith only [hd,hg,mul_pos hs (sub_pos.mpr (h.1.trans h.2.1))]
  exact one_div_pos.mpr hy
end Data
end Chambers.Portico
