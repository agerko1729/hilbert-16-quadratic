import AscendDuneArchRun261
import AscendShelfVariation261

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
variable {k T : ℝ}

open Joint
open Motion (col)
open Load (Thread)
theorem still_pivot (h:Thread p m) (hc:Sun p) (hh:p.θ<0) (he:p.R p.A=0)
    (hx:Cross p m x) (hd:deriv (Δ p m) x=0):col h.val (0,V p) (x,base p)=0:=by
  have hu := (h.reg hx.ray hx.zero).1
  have hr:col h.val rad (x,base p)=0:=by
    rw [←radial (D:=h.val) hu.differentiableAt]
    simpa only [Load.Thread.here] using hd
  have hm:Cross p (h.mark (base p)) x:=h.point.symm ▸ hx
  have h₀:gapD p h.mark (loc p x)=0:=sub_eq_zero.mpr hm.fix
  obtain ⟨w⟩:=raw h.smooth hm.pos hm.zero hm.ray h₀
  obtain ⟨q,hq⟩:=w.regular hc.range
  have hE:(0,V p)=Joint.pivot p 0:=by
    unfold V Joint.pivot Joint.pure shear bias
    ext <;> simp
  rw [hE];exact hq.unforced h₀ hr (hc.large hh) he rfl
theorem depress (h:Thread p m) (hu:Rest p) (hh:p.θ<0) (hs:Ascend.score p<0)
    (hx:Cross p m x) (hd:deriv (Δ p m) x=0) (ha:0≤a) (hv:a≤ -squeeze p) (hb:0<b):
    col h.val (0,b • (-boost p a)) (x,base p)<0:=by
  let v:Base:=(0,-squeeze p-a,p.A*a)
  have hs':squeeze p<0:=div_neg_of_neg_of_pos hs (mul_pos hu.pos (add_pos zero_lt_one hu.pos))
  have hp:0<col h.val (0,v) (x,base p):=h.push hu.toSun hx hd (Load.light p _ _ (by
    intro r hr
    rcases ha.eq_or_lt with rfl|h₀
    · simpa using mul_pos (neg_pos.mpr hs') hr
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hv) hr.le) (mul_pos hu.pos h₀)))
  have hk:=still_pivot h hu.toSun hh hu.flat hx hd
  have he:((0,b • (-boost p a)):Point)=(-b) • (((0,V p):Point)+(0,v)):=by
    ext <;> simp [boost,v] <;>ring
  rw [he]
  unfold col at hk hp ⊢
  rw [map_smul,map_add,hk,zero_add]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) hp
theorem falling_before (h:Hook f (g t) x) (hg:Track g (-boost (g t) a) b t)
    (ha:0≤a) (hv:a≤ -squeeze (g t)) (hT:s<t) (hp:∀y∈Ico s t,Runs f (g y)):False:=by
  have hr:=h.toWeak.rest
  obtain ⟨u⟩:=Load.thread h.toSun (m:=vertex (g t)) h.pos hr.zero hr.positive
  have hd:=depress u hr h.angle h.low h.edge h.flat ha hv hg.pos
  have he:=u.along h.edge rfl hg.route
  let D:=fun r=>u.val (x,base (g r))
  have h₀:D t=0:=by unfold D;rw [u.here];exact sub_eq_zero.mpr h.edge.fix
  have h₁:deriv D t<0:=he.deriv.trans_lt hd
  have hx:=eventually_nhdsWithin_sign_eq_of_deriv_neg h₁ h₀
  have hS:Duets.Stem (g t) (vertex (g t)) x:=by
    obtain ⟨r,hr,hu⟩:=Duets.longer h.edge
    exact fun y hy=>hu _ ⟨hy.1,hy.2.trans hr.le⟩
  have hk:Good (param (codeP (g t))):=by simpa using h.toGood
  have hu:=weak_stem hk (Shelf.vertex_good hk.left) (by simpa using hr.zero) (by simpa using hr.weak)
    (y:=x) (by simpa using hS)
  have hv:=hg.route.continuousAt.eventually (u.solved.and
    (u.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds (by rw [u.point];exact hr.pos))))
  obtain ⟨r,hR,hB,hE,hU⟩:=((show ∀ᶠr in 𝓝[<] t,r∈Ioo s t from Ioo_mem_nhdsLT hT).and
    ((hx.and ((hg.code.eventually hu).and hv)).filter_mono nhdsWithin_le_nhds)).exists
  have hg₀:=hp r (Ioo_subset_Ico_self hR)
  have hz:=hg₀.1.toWeak.rest
  rw [Shelf.recover] at hE
  rw [hg.fixed] at hU
  have hm:=hg₀.1.toSun.upper_eq hg₀.1.pure (m:=vertex (g r)) hz.pos hz.zero hU.2 hU.1
  have hd:0<D r:=sign_eq_one_iff.mp (hB.trans (sign_pos (sub_pos.mpr hR.2)))
  unfold D Load.Thread.val at hd
  rw [hg.fixed,hm] at hd
  exact hd.not_ge (basement hg₀.1.toGood hz.pole hg₀.2 hg₀.1.touch h.edge.ray.pos (hE hz.zero))
end Arch

end Chambers.Ascend.Dune
