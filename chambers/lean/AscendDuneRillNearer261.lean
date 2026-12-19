import AscendDuneRillForbid261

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

namespace Stream.Rill
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

variable {d:Base} {B:ℝ}
theorem swing_width (w:Sun p):swing p=(stop p-p.A)*(p.k/(1+p.A)):=by
  have hv:=w.pos
  have hk:=w.k_pos
  rw [swing_value w];unfold stop;field_simp
theorem swing_small (w:Sun p):0<p.k/(1+p.A)∧p.k/(1+p.A)<1:=by
  have hv:=add_pos zero_lt_one w.pos
  exact ⟨div_pos w.k_pos hv,(div_lt_one hv).mpr (by unfold Params.k;linarith only [w.pos,w.left])⟩
theorem drift_neg (h:Narrow p):drift p (total p)<0:=by
  have hh:0<total p:=(mul_pos h.turn (add_pos zero_lt_one h.pos)).trans_le h.margin
  unfold drift
  linarith only [div_pos hh (add_pos zero_lt_one h.pos),mul_pos h.toSun.k_pos h.turn]
theorem nonzero (h:Sun p) (hv:hi p<0):p.A≠stop p:=by
  have ht:stop p<p.A:=(div_lt_iff₀ h.k_pos).mpr (by unfold hi at hv;linarith only [hv])
  exact ht.ne'
theorem nearer (w:Sun p) (he:d.1=swing p) (hl:p.A≠stop p) (ht:t∈Ioo (0:ℝ) 1):
    (line p d t).1∈zone p∧distA p (line p d t)<distA p (read p):=by
  let k:=t*(p.k/(1+p.A))
  have hk:0<k:=mul_pos ht.1 (swing_small w).1
  have hh:k<1:=(mul_lt_of_lt_one_right ht.1 (swing_small w).2).trans ht.2
  have ha:(line p d t).1=p.A+k*(stop p-p.A):=by
    change p.A+t*d.1=_
    rw [he,swing_width w];unfold k;ring
  rcases hl.lt_or_gt with h|h
  · have hu:p.A<(line p d t).1:=by rw [ha];exact lt_add_of_pos_right _ (mul_pos hk (sub_pos.mpr h))
    have hv:(line p d t).1<stop p:=by rw [ha];linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr h)]
    refine ⟨by rw [zone,uIcc_of_le h.le];exact ⟨hu.le,hv.le⟩,?_⟩
    change |(line p d t).1-stop p| < |p.A-stop p|
    rw [abs_of_neg (sub_neg.mpr hv),abs_of_neg (sub_neg.mpr h)];linarith only [hu]
  have hu:(line p d t).1<p.A:=by rw [ha];exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hk (sub_neg.mpr h))
  have hv:stop p<(line p d t).1:=by rw [ha];linarith only [mul_lt_mul_of_pos_right hh (sub_pos.mpr h)]
  refine ⟨by rw [zone,uIcc_of_ge h.le];exact ⟨hv.le,hu.le⟩,?_⟩
  change |(line p d t).1-stop p| < |p.A-stop p|
  rw [abs_of_pos (sub_pos.mpr hv),abs_of_pos (sub_pos.mpr h)];linarith only [hu]
theorem improved (w:Sun p) (he:d.1=swing p) (hb:total p≤B)
    (hv:d.2.1<0∨(hi p<0∧total p<B)):∀ᶠt in 𝓝[>] (0:ℝ),better p B (line p d t):=by
  rcases hv with hv|⟨hu,hv⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with t ht
    have hg:(line p d t).2.1<total p:=add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht.1 hv)
    by_cases hn:p.A=stop p
    · have hh:(line p d t).1=p.A:=by change p.A+t*d.1=p.A;rw [he,swing_width w,hn,sub_self,zero_mul,mul_zero,add_zero]
      exact ⟨hh.symm ▸ start_zone p,hg.le.trans hb,.inr ⟨by unfold distA;rw [hh];rfl,hg⟩⟩
    obtain ⟨ha,hs⟩:=nearer w he hn ht
    exact ⟨ha,hg.le.trans hb,.inl hs⟩
  have h₀:(line p d 0).2.1<B:=by rw [line_zero];exact hv
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one),
    (((line_reg p d).continuous.continuousAt.snd.fst).eventually_mem (Iio_mem_nhds h₀)).filter_mono nhdsWithin_le_nhds] with t ht hb
  obtain ⟨ha,hs⟩:=nearer w he (nonzero w hu) ht
  exact ⟨ha,hb.le,.inl hs⟩

end Stream.Rill
end Chambers.Ascend.Dune
