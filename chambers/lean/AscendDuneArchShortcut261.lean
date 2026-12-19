import AscendDuneArchRatio261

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
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
def target (p:Params) (k r:ℝ):=r+(breadth p r-star p (walk p r))/k
def slider (p:Params) (k T x:ℝ):=star p (walk p x)+k*(T-x)
def slide (p:Params) (k T:ℝ):=sweep p (walk p) (slider p k T)
def shove (p:Params) (k T x:ℝ):=jump p (walk p x)-k/velocity p x+p.k*(k*(T-x))/walk p x
variable {k T : ℝ}
theorem starts (hk:k≠0):slide p k (target p k x) x=line p x:=by
  have h:slider p k (target p k x) x=breadth p x:=by unfold slider target;field_simp;ring
  simp only [slide,sweep,h,line]
theorem stops : slide p k T T=locus p (walk p T):=by simp [slide,sweep,slider,locus]
theorem sliding (hp:Sun p) (he:room p p.A≠0) (ht:t∈Ico (0:ℝ) 1) (hx:idx p <walk p t):
    Local (slide p k T) (velocity p) (fun x=>boost (slide p k T x) (shove p k T x)) t:=by
  have hw:=place hp (Ico_subset_Icc_self ht)
  have hh:=runs hp he ht
  have hn:room p (walk p t)≠0:=fun hv=>hh.track.ne (by
    change (line p t).direction.A=0
    rw [Shelf.step,show room (line p t) (line p t).A=0 from hv,zero_div])
  have hD:HasDerivAt (walk p) (velocity p t*(room p (walk p t)/(1+walk p t))) t:=
    hh.track.A.congr_deriv (congrArg (fun y=>velocity p t*y) (Shelf.step (line p t)))
  have hB:HasDerivAt (slider p k T) (velocity p t*(p.k*(p.θ-slider p k T t)/(walk p t)+shove p k T t)) t:=by
    apply (((starD hp hx).comp t hD).add (((hasDerivAt_id' t).const_sub T).const_mul k)).congr_deriv
    have hu:=hh.track.pos
    have hi:=impulse hp hx
    unfold slider shove
    field_simp at hi ⊢
    linear_combination velocity p t * hi
  exact boosted hp hw hh.track.pos hn hh.smooth hh.rate hD hB

theorem high_slide (h:Sun p) (ht:p.θ<0) (hx:idx p <walk p x) (hk:0≤k) (hT:x≤T):High (slide p k T x):=by
  have hw:0<walk p x:=(div_pos h.k_pos h.left).trans hx
  have hp:=mul_nonneg hk (sub_nonneg.mpr hT)
  have hu:Channel.Lane (slide p k T x):=lane h hw (add_pos_of_pos_of_nonneg (star_pos h ht hx) hp) ht
  refine ⟨hu,(zeros h hw).1,?_⟩
  rw [score_star hu.toSun hx,show (slide p k T x).β=slider p k T x from (zeros h hw).2]
  exact mul_nonneg (tail h hx).le (sub_nonneg.mpr (le_add_of_nonneg_right hp))

theorem zero_period (h:Sun p) (hv:idx p <walk p t) (ht:t∈Icc (0:ℝ) 1)
    (hs:Ascend.score (line p t)=0):breadth p t=star p (walk p t):=by
  have ha:=place h ht
  have hz:Sun (line p t):=sun h ha
  rw [score_star hz hv,show (line p t).β=breadth p t from (zeros h ha).2] at hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (tail h hv).ne')
theorem increasing (h:Sun p) (hv:idx p <walk p s) (ht:s∈Icc (0:ℝ) 1)
    (hs:0<Ascend.score (line p s)) (hk:0<k):s<target p k s:=by
  have ha:=place h ht
  have hz:Sun (line p s):=sun h ha
  rw [score_star hz hv,show (line p s).β=breadth p s from (zeros h ha).2] at hs
  exact lt_add_of_pos_right _ (div_pos (pos_of_mul_pos_right hs (tail h hv).le) hk)
end Arch

end Chambers.Ascend.Dune
