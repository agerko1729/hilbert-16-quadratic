import AscendDuneCourseFlex261
import AscendDuneCoursePoly261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Course
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}
open Bautin.Sky.Pull (shift edited recoil expand)
variable {u:Flight p} {d:Base} {a r:ℝ} {g:ℝ→Params}
structure Track (g:ℝ→Params) (d:Base) (a t:ℝ) : Prop where
  q:∀r,(g r).q=(g t).q
  C:∀r,(g r).C=(g t).C
  ne:d.1≠0
  pos:0<a
  A:HasDerivAt (fun r=>(g r).A) (a*d.1) t
  e:HasDerivAt (fun r=>(g r).e) (a*d.2.1) t
  j:HasDerivAt (fun r=>(g r).j) (a*d.2.2) t
def pace (g:ℝ→Params) (d:Base) (t r:ℝ):=((g r).A-(g t).A)/d.1
@[simp] theorem pace_same (g:ℝ→Params) (d:Base) (t:ℝ):pace g d t t=0:=by simp [pace]
theorem Track.paceD (h:Track g d a t):HasDerivAt (pace g d t) a t:=
  ((h.A.sub_const _).div_const _).congr_deriv (mul_div_cancel_right₀ _ h.ne)
theorem Track.height (h:Track g d a t) (r:ℝ): (g r).A=(g t).A+pace g d t r*d.1:=by
  rw [pace,div_mul_cancel₀ _ h.ne];ring
theorem precedes {w:ℝ→ℝ} (hd:HasDerivAt w r t) (hr:0<r) (he:w t=0):
    ∀ᶠx in 𝓝[<] t,w x<0:=by
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos (hd.deriv.trans_gt hr) he).filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with u hu hv
  exact sign_eq_neg_one_iff.mp (hu.trans (sign_neg (sub_neg.mpr hv)))
theorem Track.press (h:Track g d a t) (hr:0<r) (M s:ℝ):
    ∀ᶠx in 𝓝[<] t, let c:=pace g d t x
      c<0 ∧ s*((g x).e-(g t).e-c*d.2.1)+c*r<0 ∧
            s*((g x).j-(g t).j-c*d.2.2)+c*r+c^2*M<0:=by
  let c:=pace g d t
  have hc:=h.paceD
  have h₀:c t=0:=pace_same ..
  have he:HasDerivAt (fun x=>s*((g x).e-(g t).e-c x*d.2.1)+c x*r) (a*r) t:=by
    apply ((((h.e.sub_const _).fun_sub (hc.mul_const _)).const_mul _).fun_add (hc.mul_const _)).congr_deriv
    ring
  have hj:HasDerivAt (fun x=>s*((g x).j-(g t).j-c x*d.2.2)+c x*r+(c x)^2*M) (a*r) t:=by
    apply (((((h.j.sub_const _).fun_sub (hc.mul_const _)).const_mul _).fun_add
      (hc.mul_const _)).fun_add ((hc.pow 2).mul_const _)).congr_deriv
    simp
  exact (precedes hc h.pos h₀).and ((precedes he (mul_pos h.pos hr) (by simp [h₀])).and
    (precedes hj (mul_pos h.pos hr) (by simp [h₀])))
def Lift.left (h:Lift u) (x:ℝ):=edited u.tangent h.f x
def Lift.right (h:Lift u) (x:ℝ):=edited u.ratioTerm h.g x
def Lift.load (h:Lift u) (c:Params) (x y:ℝ):=
  res c (h.left x y) y-h.right x y*Flight.run c (h.left x y) y
theorem Lift.press (h:Lift u) (hq:c.q=p.q) (hC:c.C=p.C) (ha:c.A=p.A+x*d.1) (hy:0<y):
    h.load c x y=(c.e-p.e-x*d.2.1)*y+(c.j-p.j-x*d.2.2)+
      x*h.act d y+x^2*recoil p d (h.f y) (h.g y) y :=by
  have he:h.load c x y=(c.e-p.e-x*d.2.1)*y+(c.j-p.j-x*d.2.2)+h.load (shift p d x) x y:=by
    unfold load
    generalize h.left x y=m
    generalize h.right x y=n
    simp only [res,Flight.run,off,Bautin.Sky.dip,Bautin.Sky.g,Params.k,shift,hq,hC,ha]
    ring
  rw [he]
  unfold load left right edited
  rw [Bautin.Sky.Pull.expand]
  have hz:u.ratioTerm y*Flight.run p (u.tangent y) y=res p (u.tangent y) y :=
    div_mul_cancel₀ _ (u.run_pos hy).ne'
  unfold act signal
  linarith only [hz]
end Course
end Chambers.Ascend.Dune
