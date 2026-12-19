import SkiesHollyBlock261
import SkiesBirchWarm261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

open Chambers.Affine Trine Coast Birch
variable {w:Data} {r:Pole w}
def liftJ (f:Coeff):=f 1+2*f 3*hP f
def read (f:Coeff):Params:=
  ⟨qP f,f 3*(f 3*qP f-1)/bP f^2,(aP f-sP f)/sP f,
    (f 3*hP f+liftJ f-2*qP f*f 3*liftJ f)/(bP f^2*sP f),
    (lP f-f 3*gP f-hP f*liftJ f+qP f*liftJ f^2)/(bP f*sP f)^2⟩
theorem read_eq (h:r.Shore) (hs:r.σ=1):read w.f=h.par:=by
  obtain ⟨hk,_,hd⟩:=read_data h.h
  obtain ⟨hl,hq,hb,_,hg⟩:=pP h.h hs
  obtain ⟨ha,hj⟩:=a_eq h hs
  have hh:hP w.f=r.H:=by rw [hP,hd,rootP h.h hs,hl];rfl
  have hJ:liftJ w.f=r.J:=by rw [liftJ,hk,hd,hh];rfl
  have hC:r.raw.C=w.k*(w.k*r.tilt-1):=rfl
  have hE:r.raw.e=w.k*r.H+r.J-2*r.tilt*w.k*r.J:=by simp only [Pole.raw,hs,one_mul]
  have hj':r.raw.j=r.l-w.k*r.g-r.H*r.J+r.tilt*r.J^2:=by simp only [Pole.raw,hs,one_mul]
  unfold read
  rw [hk,hl,hq,hb,hg,ha,hj,hh,hJ,add_sub_cancel_left,←hC,←hE,show r.raw.g=r.g from rfl,←hj']
  rfl
theorem read_ct (h:r.Shore) (hs:r.σ=1):ContinuousAt (fun f=>code (read f)) w.f:=by
  have hd:2*(w.f 3-1)≠0:=by rw [(read_data h.h).1];exact (mul_pos (by norm_num) (sub_pos.mpr h.h.k)).ne'
  have hn:lP w.f≠0:=by rw [(pP h.h hs).1];exact r.nonzero h.h
  have hb:bP w.f≠0:=by rw [(pP h.h hs).2.2.1];exact h.ray.B_ne
  have hv:sP w.f≠0:=by rw [(a_eq h hs).2];exact h.ray.hs.ne'
  have hi (i:Fin 12):ContinuousAt (fun f:Coeff=>f i) w.f:=(continuous_apply i).continuousAt
  have h₁:ContinuousAt zP w.f:=by unfold zP;fun_prop (disch:=assumption)
  have h₂:ContinuousAt lP w.f:=((hi 3).mul h₁).add ((((hi 3).sub continuousAt_const).mul h₁).add (hi 4))
  have h₃:ContinuousAt qP w.f:=h₁.div h₂ hn
  have h₄:ContinuousAt hP w.f:=(((hi 1).mul h₁).add (hi 2)).neg.div h₂ hn
  have h₅:ContinuousAt bP w.f:=(((continuousAt_const.mul (hi 3)).mul h₃).sub (hi 3)).sub continuousAt_const
  have h₆:ContinuousAt dP w.f:=h₄.sub ((continuousAt_const.mul h₃).mul ((hi 1).add ((continuousAt_const.mul (hi 3)).mul h₄)))
  have h₇:ContinuousAt gP w.f:=(((((hi 3).mul (h₄.pow 2)).add ((hi 1).mul h₄)).add (hi 0)).sub h₁).neg
  have h₈:ContinuousAt aP w.f:=by unfold aP;fun_prop (disch:=assumption)
  have h₉:ContinuousAt sP w.f:=by unfold sP;fun_prop (disch:=assumption)

  have hc:=hi 3
  have hJ:ContinuousAt liftJ w.f:=(hi 1).add ((continuousAt_const.mul hc).mul h₄)
  unfold code base read;dsimp
  refine (h₃.prodMk ((hc.mul ((hc.mul h₃).sub continuousAt_const)).div (h₅.pow 2) (pow_ne_zero _ hb))).prodMk
    (((h₈.sub h₉).div h₉ hv).prodMk (ContinuousAt.prodMk ?_ ?_))
  · exact (((hc.mul h₄).add hJ).sub (((continuousAt_const.mul h₃).mul hc).mul hJ)).div ((h₅.pow 2).mul h₉)
      (mul_ne_zero (pow_ne_zero _ hb) hv)
  exact (((h₂.sub (hc.mul h₇)).sub (h₄.mul hJ)).add (h₃.mul (hJ.pow 2))).div ((h₅.mul h₉).pow 2)
    (pow_ne_zero _ (mul_ne_zero hb hv))
end Chambers.Skies.Median.Haven.Holly