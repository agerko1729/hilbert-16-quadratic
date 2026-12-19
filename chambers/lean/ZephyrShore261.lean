import ZephyrFerry261
import ZephyrEarlier261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

theorem lower (hp:Good p) (a:Bay p.flipped m) (hn:¬∃x,Cross p.flipped m x):Top p:=by
  intro G hg
  obtain ⟨z,hz,hs⟩:=Basin.encloses hg
  rcases (station hp.toSun hz).1.lt_or_gt with hy|hy
  swap;exact upper_orbit hg hs hz hy
  have hv:0<(p.flipPoint z).2:=div_pos (neg_pos.mpr hy) hp.pos
  have he:p.flipped.field.eval (p.flipPoint z)=0:=by rw [p.flipped_field hp.pos.ne',hz];simp
  have hh: z∈p.field.marks:=⟨G,strong_orbit hg hz (horiz _) (hp.back hz hy).ne hs⟩
  have ho: p.flipPoint z∈p.flipped.field.marks:=(p.flipConjugacy hp.pos.ne').mark hh
  rw [a.unique _ hv he] at ho
  obtain ⟨H,hH⟩:=ho
  exact (hn (crossed a.zero a.upper hH.1.1 hH.2.2)).elim

def opposite (p:Params) (a:Plane) (t:ℝ):Point:=
  ((1/base p t,1/(1+t)),(model (path p t).flipped,(a.1/(1/base p t),a.2/(1/(1+t)))))
theorem opp_smooth (h:Sun p) (a:Plane) (ht:0≤x):ContinuousAt (opposite p a) x:=by
  have ha:=h.pos
  have hb:0<1+2*p.q:=by linarith only [h.left]
  have hc:ContinuousAt (fun x=>model (path p x).flipped) x:=by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [model,path,Params.flipped,base,inc] <;>fun_prop (disch:=positivity)
  unfold opposite base
  fun_prop (disch:=positivity)
theorem ratio (h:Sun p) (ht:0≤x):1/base p x/(1/(1+x))=1+inc p x:=by
  have ha:=h.pos
  dsimp [base,inc];field_simp;ring

theorem vacant {t:ℝ} (hp:Good p) (ht:0<t) (hE:∀r∈Ico 0 t,Rig 1 true (path p r)):Top (path p t):=by
  let k:=sheared hp.toSun ht.le
  obtain ⟨m,a,hv,_⟩:=behind (k.good hp)
  apply lower (k.good hp) a
  rintro ⟨x,hx⟩
  have hh:=k.mirror.rear hx hv
  let z:=k.mirror.widen m
  have hz:p.flipped.field.eval z=0:=by rw [evalu,←k.mirror.zero,←evalu,a.zero]
  have hl:0<z.2:=mul_pos k.mirror.width a.upper
  have he:opposite p z t=((1/base p t,1/(1+t)),(model (path p t).flipped,m)):=by
    change (_,(_,k.mirror.shrink (k.mirror.widen m)))=_
    rw [show k.mirror.shrink (k.mirror.widen m)=m from k.mirror.frame.left_inv m]
  rw [←he] at hh
  obtain ⟨r,hr,hy⟩:=((show ∀ᶠr in 𝓝[<] t,r∈Ioo 0 t from Ioo_mem_nhdsLT ht).and
    (((opp_smooth hp.toSun _ ht.le).eventually hh).filter_mono nhdsWithin_le_nhds)).exists
  let v:=(sheared hp.toSun hr.1.le).mirror
  have hg:1/base p r/(1/(1+r))<1/base p t/(1/(1+t)):=by
    rw [ratio hp.toSun hr.1.le,ratio hp.toSun ht.le]
    linarith only [climb hp.toSun hr.1.le hr.2]
  have hu:0<(v.shrink z).2:=div_pos hl v.width
  obtain ⟨y,hc⟩:=hy _ v (v.undo z) rfl hg (v.mark hz) hu
  change Cross (path p r).flipped (v.shrink z) y at hc
  obtain ⟨_,_,hb⟩:=hE _ (Ioo_subset_Ico_self hr)
  obtain ⟨w,J,hT,_⟩:=behind hb.good
  rw [←J.unique _ hu hc.zero] at hT
  exact hb.toGlass.no_other ⟨_,strong_orbit hc.periodic hc.zero (horiz _) hT.ne' hc.surrounds⟩ hu

end Zephyr
end Chambers.Ascend.Dune
