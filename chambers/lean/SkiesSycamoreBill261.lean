import SkiesSycamoreTwin261
import SkiesSycamoreBend261
import AscendBasinFar261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Sycamore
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

open FourCycles.Confinement
theorem low_e (h : Area p) (hq:0<p.q) (hc:p.C<0) (hx:x∈Ioo (0:ℝ) 1) (hm:well p x<0) :
    Basin.cutoff p<p.e := by
  have hv := hx.1
  have hk := h.t_pos
  have ha := h.pos
  have hj:0≤p.j:=(h.bias_pos hq (h.top hc)).le
  unfold well Confinement.c₁ Confinement.c₂ at hm
  have hs := sub_neg.mp (h.slant hx.1 hx.2)
  have hy : p.q*p.A^2*p.t^2+x^3*(p.C*x-p.e)≤p.A^2*p.t*x := by
    linarith only [hm,mul_nonneg hj (sq_nonneg x),
      mul_nonneg (show 0≤p.A*p.t*x by positivity) (sub_nonneg.mpr hx.2.le)]
  have hw : p.q*p.t≤x := by
    apply le_of_mul_le_mul_left (a:=p.A^2*p.t) _ (by positivity)
    linarith only [hy,mul_nonneg (pow_pos hv 3).le (sub_nonneg.mpr hs.le)]
  have hr : x^2*(p.C*x-p.e)≤p.A^2*p.t := by
    apply le_of_mul_le_mul_left (a:=x) _ hv
    linarith only [hy,show 0≤p.q*p.A^2*p.t^2 by positivity]
  have hu : p.C*x-p.e≤p.A^2*p.t/(p.q*p.t)^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
      (sub_nonneg.mpr hs.le)).trans hr
  unfold Basin.cutoff
  linarith only [hu,mul_le_mul_of_nonneg_right (neg_abs_le p.C) hv.le,
    mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg p.C)]


theorem inner (h:Area p) (hq:0<p.q) (hy:y∈Icc (0:ℝ) 1) (he:well p y≤0):y∈Ioo (0:ℝ) 1:=by
  have hu:0<well p 0:=by
    simp only [well,c₂]
    have ht:=h.t_pos;have ha:=h.pos
    simp;positivity
  have hv:0<well p 1:=by rw [well_val p zero_lt_one,one_pow,one_mul];exact h.R_one
  exact ⟨lt_of_le_of_ne hy.1 (fun hh=>hu.not_ge (hh ▸ he)),lt_of_le_of_ne hy.2 (fun hh=>hv.not_ge (hh ▸ he))⟩
def fieldSet (p:Params):Set Base:={v|v.1≤p.A∧Area (fit p v)∧side (fit p v) false∧0<p.q∧p.C<0}
theorem compact_field (p : Params) : IsCompact (closure (fieldSet p)):=by
  let E:=Basin.cutoff p
  let K := |p.C+(1+p.q)*p.t^2| *(1+|p.A|)
  let M := Icc (2:ℝ) p.A ×ˢ (Icc E K ×ˢ Icc (0:ℝ) (K-E))
  have hM : IsCompact M := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hc := hM.image (fill_cont p)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro v ⟨hv,ha,⟨y,hy,hh⟩,hq,hc⟩
  have he:E≤v.2.1:=by
    have hi:=low_e ha hq hc (inner ha hq hy hh.le) hh
    have hA:0<v.1:=ha.pos
    have ht:0<p.t:=ha.t_pos
    have hk:v.1^2*p.t/(p.q*p.t)^2≤p.A^2*p.t/(p.q*p.t)^2:=by gcongr
    change -|p.C|-v.1^2*p.t/(p.q*p.t)^2-1<v.2.1 at hi
    unfold E Basin.cutoff;linarith only [hi,hk]
  have hh := (fit p v).interpolate_e ha.pos ha.bank.ne'
  change v.2.1=(p.C+(1+p.q)*p.t^2)*(1-v.1)-(fit p v).β-(fit p v).α at hh
  have hl : 2<v.1 := ha.large
  have hk : (p.C+(1+p.q)*p.t^2)*(1-v.1) ≤ K := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr (by
      constructor <;> linarith only [hl,hv,le_abs_self p.A])) (abs_nonneg _)
  have hb := ha.theta.trans ha.back
  refine ⟨(v.1,v.2.1,(fit p v).α),⟨⟨hl.le,hv⟩,⟨he,?_⟩,ha.alpha,?_⟩,from_area ha⟩
  · exact (by linarith only [hh,hk,hb,ha.alpha] : v.2.1≤K)
  exact (by linarith only [hh,hk,he,hb] : (fit p v).α≤K-E)


def bill (p:Params) (y:ℝ):=well p y/X p^6
def Paid (b:ℝ) (p:Params) (y:ℝ):=y∈Ioo 0 1∧bill p y≤b∧b<0
theorem value (h:Area p) {b:ℝ} (hb:Paid b p y):well p y<0:=by
  exact (div_neg_iff.mp (hb.2.1.trans_lt hb.2.2)).resolve_left (fun e=>(pow_pos (Vale.X_pos h) _).not_gt e.2) |>.1
theorem buy (h:Area p) (hq:0<p.q) (ho:side p false):∃b y,Paid b p y:=by
  obtain ⟨y,hy,hh⟩:=ho
  exact ⟨_,y,inner h hq hy hh.le,le_rfl,div_neg_of_neg_of_pos hh (pow_pos (Vale.X_pos h) _)⟩
abbrev Tile:=Base×ℝ
theorem pay_ct (h:Area p):ContDiffAt ℝ 1 (fun z:Tile=>bill (fit p z.1) z.2) (base p,y):=by
  have he:X p^6≠0:=(pow_pos (Vale.X_pos h) _).ne'
  unfold bill
  refine ((well_reg p).of_le (by simp)).contDiffAt.div ?_ he
  unfold X Params.k fit;fun_prop
end Chambers.Skies.Median.Haven.Sycamore