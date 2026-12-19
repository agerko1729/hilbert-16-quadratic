import ZephyrCliffDirection261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}
open Basin (Mark Patch)
open Basin.Vale (Pin)
open FourCycles.Confinement (Signed HasRay)
variable {a:Patch→Plane} {H:Signed (field (model p)) (vertex p)}

def patch (v:ChartZ):Patch:=Basin.code (param v)
theorem patch_start (p:Params):patch (codeP p)=Basin.code p:=by simp [patch]
theorem patch_reg (h:Sun (param v)):ContDiffAt ℝ 1 patch v:=by
  have hq:0<v.1.1:=h.left
  unfold patch Basin.code Ascend.base Shelf.form;dsimp;fun_prop (disch:=positivity)
theorem small_sign (h:Backing 1 true p m z) (hr:Basin.Vale.Core p m L) (hx:x∈Ioc 0 L):Δ p m x<0:=by
  by_contra! hn
  have he:x<L:=lt_of_le_of_ne hx.2 (fun e=>hr.2.2.not_ge (e ▸ hn))
  have hh (s) (hs:s∈Icc x L):HasRay p.field m s:=hr.2.1 _ ⟨hx.1.trans_le hs.1,hs.2⟩
  obtain ⟨r,hk,hv,hd⟩:=FourCycles.One.Stable.find_cross false (f:=Δ p m) he
    (fun t ht=>((hh t ht).regular h.zero).1.sub analyticAt_id) ⟨hn,hr.2.2.le⟩
  have hx:Cross p m r:=⟨h.zero,h.up,hh _ hk,sub_eq_zero.mp hv⟩
  obtain ⟨s,hs,hS⟩:=h.rises
  exact (hS r (h.toGlass.ones hs hx).le hx).not_ge hd
def bend (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)) (w:ℝ×ChartZ):=
    w.2.2.2.2+w.1^2*Basin.Vale.Germ.tuned a H (w.1,patch w.2)
def Sound (a:Patch→Plane) (H:Signed (field (model p)) (vertex p)) (x:ℝ) (v:ChartZ):=
  0<x→(Δ (param v) (a (patch v)) x<0 ↔ bend a H (x,v)<0)
variable (h:Air p) (w:Mark p) (ha:Pin p (vertex p) a) (H:Signed (field (model p)) (vertex p))
include h w ha
theorem bend_reg:ContDiffAt ℝ 1 (bend a H) (0,codeP p):=by
  have hh:ContDiffAt ℝ 1 (fun z:ℝ×ChartZ=>(z.1,patch z.2)) (0,codeP p):=
    contDiffAt_fst.prodMk ((patch_reg (v:=codeP p) (by simpa using h.toSun)).comp (f:=Prod.snd) (0,codeP p) contDiffAt_snd)
  have hg:=Basin.Vale.Germ.tuned_reg (H:=H) w ha
  rw [←patch_start] at hg
  have hi:=hg.comp (f:=fun z:ℝ×ChartZ=>(z.1,patch z.2)) _ hh
  exact contDiffAt_snd.snd.snd.snd.add ((contDiffAt_fst.pow 2).mul hi)
theorem sound:∀ᶠz:ℝ×ChartZ in 𝓝 (0,codeP p),Sound a H z.1 z.2:=by
  have hc:= (patch_reg (v:=codeP p) (by simpa using h.toSun)).continuousAt.tendsto
  rw [patch_start] at hc
  have ht:Tendsto (fun z:ℝ×ChartZ=>(z.1,patch z.2)) (𝓝 (0,codeP p)) (𝓝 (0,Basin.code p)):=
    continuousAt_fst.tendsto.prodMk_nhds (hc.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually (Basin.Vale.Germ.open_formula w ha H)] with z hz hx
  obtain ⟨hu,he⟩:=hz hx
  have hd:Basin.Vale.depth (patch z.2)=z.2.2.2.2:=Shelf.height_form z.2
  rw [hd] at he
  change Δ (param z.2) (a (patch z.2)) z.1=_ at he
  rw [he];exact ⟨fun h=>neg_of_mul_neg_right h (mul_pos hx hu).le,fun h=>mul_neg_of_pos_of_neg (mul_pos hx hu) h⟩
end Chambers.Ascend.Dune.Zephyr.Cliff