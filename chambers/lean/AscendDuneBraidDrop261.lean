import AscendDuneBraidLimit261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

theorem corridor (w:Good p):Stream.Exit p:=by
  have he:0<p.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one w.pos)).mp w.away
  intro y hy ht
  rcases hy.eq_or_lt with rfl|hy
  ·exact he
  exact Dune.rise w.pure ht hy he.le

theorem infinity_zero (h:Sun p) (B:ℝ):∀ᶠy in 𝓝 (0:ℝ),y≠0→B<p.R y:=by
  have hz:0<c₂ p:=by
    have ha:=h.pos
    have hq:=h.left
    have hk:0<p.t:=inv_pos.mpr h.bank
    unfold c₂;positivity
  let F:=fun y:ℝ=>p.C*y^4+p.e*y^3+(p.j-p.A*p.t-B)*y^2+c₁ p*y+c₂ p
  have ht:0<F 0:=by simpa [F]
  have hc:Continuous F:=by unfold F;fun_prop
  filter_upwards [hc.continuousAt.eventually_mem (Ioi_mem_nhds ht)] with y hy hn
  have he:(p.R y-B)*y^2=F y:=by
    rw [p.R_expand hn];unfold F c₁ c₂;field_simp;ring
  exact sub_pos.mp (pos_of_mul_pos_left (he.trans_gt hy) (sq_nonneg _))

def flow (p:Params) (s t:ℝ):Params:={p with e:=p.e-s*t,j:=p.j-t}
@[simp] theorem flow_zero (p:Params) (s:ℝ):flow p s 0=p:=by simp [flow]
theorem sun (h:Sun p) (s t:ℝ):Sun (flow p s t):=⟨h.pos,h.left,h.right,h.down,h.gap⟩
theorem force_flow (p:Params) (s t y:ℝ):(flow p s t).R y=p.R y-(s*y+1)*t:=by
  unfold Params.R Params.xNull flow;dsimp;ring
theorem flow_reg (p:Params) (s:ℝ):Continuous (fun t=>codeP (flow p s t)):=by
  dsimp [Shelf.code,flow,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
theorem flow_heat (hs:0<s) (ht:0<t):Heat (flow p s t) p:=by
  refine ⟨rfl,rfl,fun {y} hy=>?_⟩
  dsimp [flow];linarith only [show 0<(s*y+1)*t by positivity]
def margin (p:Params):=p.A*p.β-p.α
theorem margin_eq (hp:Sun p) (s t:ℝ):margin (flow p s t)=margin p-t:=by
  unfold margin Params.α Params.β
  simp only [show (flow p s t).A=p.A from rfl,force_flow]
  have :=hp.pos;field_simp;ring
theorem choose_flow (w:Good p) (B:ℝ):∃s>0,∀t∈Icc 0 B,Stream.Exit (flow p s t):=by
  obtain ⟨δ,hδ,hg⟩:=Metric.eventually_nhds_iff.mp (infinity_zero w.toSun B)
  refine ⟨1/δ,by positivity,fun t ht y hy hv=>?_⟩
  rw [force_flow]
  rcases lt_or_ge (-δ) y with he|he
  · have hr:=hg (y:=y) (by rw [Real.dist_eq,sub_zero,abs_of_neg hv];linarith only [he]) hv.ne
    linarith only [hr,ht.2,mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤1/δ) hv.le) ht.1]
  have hr:1/δ*y+1≤0:=by
    rw [one_div_mul_eq_div]
    linarith only [(div_le_iff₀ hδ).mpr (show y≤(-1)*δ by linarith only [he])]
  linarith only [corridor w y hy hv,mul_nonpos_of_nonpos_of_nonneg hr ht.1]

end Braid
end Chambers.Ascend.Dune
