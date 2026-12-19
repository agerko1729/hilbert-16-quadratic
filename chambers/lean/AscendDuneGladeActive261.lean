import AscendDuneGladeRigid261
import AscendDuneCool261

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


namespace Glade
open FourCycles Confinement Restoration One.Stable
open Duets (Cold)
open Gulf (Rail Desk)
variable {p:Params} {a b t s:ℝ}
local notation "idx" => FourCycles.One.index

def drive:Drive:=⟨0,0,1⟩
theorem code_shift (g:Drive) (p:Params):Continuous (fun t=>codeP (g.shift p t)):=by
  unfold Shelf.code Drive.shift Ascend.height ceiling Ascend.base Params.t;dsimp;fun_prop
theorem positive_drive (p:Params) (ht:0<t):Heat p (drive.shift p t):=by
  refine ⟨rfl,rfl,fun _=>?_⟩
  simp only [drive,Drive.shift,mul_zero,add_zero,mul_one];linarith only [ht]
theorem breaks (w:Good p) (ht:p.θ<0) (hs:p.field.trace m<0) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    ∀ᶠt in 𝓝[>] (0:ℝ),Good (drive.shift p t) ∧ (drive.shift p t).θ<0 ∧
      ∃m,(drive.shift p t).field.trace m<0 ∧ Nonempty (Fence.Port.Pair (drive.shift p t) m):=by
  let g:=drive
  have hdet:0<(g.shift p 0).field.det m:=by simpa using good_det (enclosed_good hx.surrounds hx.zero)
  have he:(g.shift p 0).field.eval m=0:=by simpa using hx.zero
  obtain ⟨z,hz,ha,hz'⟩:=g.analytic_mark p w.range hx.pos he hdet
  have h₁:Cross (g.shift p 0) (z 0) x:=by simpa only [Drive.zero,hz] using hx
  obtain ⟨P,hP⟩:=rail w ht hs hx
  have hn:One.Stable.Neutral (g.shift p 0):=by simpa using opposite_neutral hP.repr hP.sink
  have hV:=ChamberInputs.DriveTest.split_returns w.range w.left (g:=g) (by simp [g,drive,Drive.eval])
    ha hz' h₁ (hn _ _ h₁) (show x∈Ioo 0 (x+1) from ⟨hx.ray.pos,lt_add_one _⟩)
  have h₀:deriv (rayReturn (g.shift p 0).field (z 0)) x=1:=by
    rw [Duets.D,delta_eq hx.ray hx.zero] at hd
    simpa only [Drive.zero,hz] using sub_eq_zero.mp hd
  have hC:ContinuousAt (fun t=>(g.shift p t).field.trace (z t)) 0:=by
    have hZ:=ha.continuousAt
    simp only [Params.field,Field.trace,Poly.dx,Poly.dy,Drive.shift];fun_prop
  have hQ:Good (param (codeP (g.shift p 0))):=by simpa using w
  have hc:∀ᶠt in 𝓝 (0:ℝ),Good (g.shift p t)∧(g.shift p t).field.trace (z t)<0:=by
    filter_upwards [(code_shift g p).continuousAt.eventually hQ.near,
      hC.eventually_mem (Iio_mem_nhds (by simpa only [Drive.zero,hz] using hs))] with t hG hT
    exact ⟨by simpa using hG,hT⟩
  filter_upwards [hV,hc.filter_mono nhdsWithin_le_nhds] with t ⟨v,u,_,_,hv,hu,_,_,he⟩ hT
  have ht':(drive.shift p t).θ<0:=by rw [Drive.shifted_θ];simpa [drive] using ht
  exact ⟨hT.1,ht',z t,hT.2,⟨⟨v,u,hv,hu,he h₀⟩⟩⟩
theorem inactive (w:Good p) (ht:p.θ<0) (hs:p.field.trace m<0) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    ¬Nonempty (Bautin.Sky.Flight p):=by
  rintro ⟨v⟩
  obtain ⟨t,hT,hG,ht,m,hm,⟨a⟩⟩:=(eventually_mem_nhdsWithin.and (breaks w ht hs hx hd)).exists
  have hg:=falls hG ht hm a
  let u:=positive_drive p hT
  let W:=hG.toSun.bay hG.pure a.left.pos a.left.zero
  have hf:=Limit.simple_finite_fixed (fun z he=>(hG.pure z he).ne') hG.toSun.infinity
  exact no_lee W hf hg (u.lee W.region v) (u.cuts W v)

end Glade

end Chambers.Ascend.Dune
