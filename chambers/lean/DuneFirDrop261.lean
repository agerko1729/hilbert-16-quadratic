import DuneFirStock261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Glade.Fir
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Roof Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
local notation "idx" => FourCycles.One.index
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s a b:ℝ} {v:ChartZ}
open Arch (chart point port)
open Arch.Twig.Tie (Eligible)

def Z (p:Params) (x:ℝ):=(x*(1+p.A)-1)*(1+2*x)^2*p.β/(1+p.A)^2
def frame (p:Params) (x:ℝ):=Arch.axis (Z p x) x
def drop (p:Params) (x:ℝ):=point (frame p x) p.A p.β
namespace Big
variable (h:Big p)
include h
theorem topZ:Z p p.q=Arch.depthW p:=by
  have ha:=h.pos
  have he:=h.fair
  unfold Ascend.score Params.k at he
  unfold Z Arch.depthW Params.k
  apply (div_eq_iff (by positivity)).mpr
  linear_combination (1+2*p.q)^2*he
theorem baseZ:Z p (Q p)=0:=by
  unfold Z Q;rw [div_mul_cancel₀ _ (add_pos zero_lt_one h.pos).ne'];ring
theorem self:drop p p.q=p:=by
  unfold drop frame;rw [h.topZ,congr_point (c:=Arch.axis (Arch.depthW p) p.q) (p:=p) rfl (Arch.restore h.toSun)]
  exact Arch.self h.toHigh.rest
theorem interior (hx:x∈Ioc (Q p) p.q):Z p x∈Ioo (0:ℝ) (1/4):=by
  have hv:=h.pos
  have hu:=h.away
  have he:=h.bounds.1.trans hx.1
  have hd:0<x*(1+p.A)-1:=sub_pos.mpr ((div_lt_iff₀ (by positivity)).mp hx.1)
  have hb:=hx.2
  refine ⟨by unfold Z;positivity,?_⟩
  apply lt_of_le_of_lt _ (h.topZ.trans_lt (Arch.depth_bound h.toSun h.angle).2)
  unfold Z;gcongr
  exact (hd.trans_le (sub_le_sub_right (mul_le_mul_of_nonneg_right hb (by positivity)) _)).le
theorem color (hx:x∈Icc (Q p) p.q):0<x ∧ x<1:=⟨h.bounds.1.trans_le hx.1,hx.2.trans_lt h.right⟩
theorem cont (hx:x∈Icc (Q p) p.q):ContinuousAt (fun u=>codeP (drop p u)) x:=by
  have hv:=h.pos
  obtain ⟨hu,he⟩:=h.color hx
  have hk:=sub_pos.mpr he
  simp only [drop,Arch.recorded,chart,frame,Arch.axis,Params.t,Z]
  fun_prop (disch:=positivity)
theorem fair_at (hx:x∈Icc (Q p) p.q) (hw:Sun (frame p x)):Ascend.score (drop p x)=0:=by
  obtain ⟨hu,he⟩:=h.color hx
  have hk:=sub_pos.mpr he
  have hv:=h.pos
  unfold Ascend.score drop
  rw [(Arch.zeros hw h.pos).2]
  change (x*p.A-(1-x))*p.β+(1-x)*(1+p.A)^2*((frame p x).θ)=0
  simp only [frame,Arch.axis,Params.θ,Params.k,Z]
  field_simp;ring
theorem ample_at (hx:x∈Ioc (Q p) p.q):Big (drop p x):=by
  have hk:=Ioc_subset_Icc_self hx
  obtain ⟨w,ht,_⟩:=Arch.axis_data (h.interior hx) (h.color hk)
  have he:Sun (drop p x):=Arch.sun w h.pos
  have hs:(drop p x).α=0∧(drop p x).β=p.β:=Arch.zeros w h.pos
  have hp:budget (drop p x).A<(drop p x).β:=by rw [hs.2];exact h.paid
  have hg:=solvent he hs.1 ht.le h.tall hx.1.le hp
  have hv:5<Focused.strength (drop p x):=by
    change 5<(1+2*x)*(1+p.A)
    have hu:1<x*(1+p.A):=(div_lt_iff₀ (add_pos zero_lt_one h.pos)).mp hx.1
    linarith only [hu,h.tall]
  exact ⟨⟨⟨hg,ht,hs.1,h.fair_at hk w,hv.le⟩,hv⟩,h.tall,hx.2.trans h.small,hp⟩
end Big
end Chambers.Ascend.Dune.Glade.Fir