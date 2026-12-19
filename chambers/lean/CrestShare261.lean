import CrestSecant261
import CrestResidue261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}
namespace Below
variable {m:Plane}
variable {q a c:ℝ}

def share (q a u y:ℝ):=y^q*dslope (fun z:ℝ=>z^a) u y
theorem share_reg (hy:0<y) (hu:0<u):ContDiffAt ℝ 1 (share q a u) y:=by
  have hf:ContDiffAt ℝ 2 (fun z:Plane=>z.2^a) (0,y):=(power_reg a hy).comp (0,y) contDiffAt_snd
  have hg:ContDiffAt ℝ 2 (fun z:Plane=>z.2^a) (0,u):=(power_reg a hu).comp (0,u) contDiffAt_snd
  have hh:=RootsChart.cut_one (u:=u) hf hg
  have hd:ContDiffAt ℝ 1 (dslope (fun z:ℝ=>z^a) u) y:=hh.comp y (contDiffAt_const.prodMk contDiffAt_id)
  exact ((power_reg q hy).of_le (by norm_num)).mul hd
theorem share_eq (hy:y<u):share q a u y=chord q a u y:=by
  unfold share chord
  rw [dslope_of_ne _ hy.ne,slope_def_field]
  have hn:=sub_ne_zero.mpr hy.ne
  have hh:=sub_ne_zero.mpr hy.ne'
  field_simp;ring
theorem share_id (q a u y:ℝ):y^q*(y^a-u^a)=(y-u)*share q a u y:=by
  have he:=RootsChart.uncut (fun z:Plane=>z.2^a) (0,y) u
  change y^a=u^a+(y-u)*dslope (fun z:ℝ=>z^a) u y at he
  unfold share;rw [he];ring
theorem share_down (hq:q<0) (ha:0<a) (hb:a≤1-2*q):StrictAntiOn (share q a u) (Ioo 0 u):=by
  intro y hy x hx h
  rw [share_eq hy.2, share_eq hx.2]
  exact decreases hq ha hb hy hx h
theorem share_top (hq:q<0) (ha:0<a) (hb:a≤1-2*q) (hy:y∈Ioo 0 u):
    share q a u u≤share q a u y:=by
  have hu:=hy.1.trans hy.2
  have ht:= (share_reg (q:=q) (a:=a) hu hu).continuousAt
  refine le_of_tendsto (ht.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio u))) ?_
  filter_upwards [Ioo_mem_nhdsLT hy.2] with z hz
  exact (share_down hq ha hb hy ⟨hy.1.trans hz.1,hz.2⟩ hz.1).le

def diff (p:Params) (a c u y:ℝ):=c*scale p u y-share p.q a u y
structure Rate (p:Params) (a c u:ℝ):Prop where
  region:Area p
  dn:p.q<0
  tip:p.A<u
  rad:p.R u=0
  pos:0<a
  lo:a≤1-2*p.q
  price:0<c
  even:diff p a c u p.A=0
theorem choose (h:Area p) (hq:p.q<0) (hu:p.A<u) (hr:p.R u=0)
    (hm:p.field.eval m=0) (hy:0<m.2) (ht:p.field.trace m≤0) (ha:0<a) (hb:a≤1-2*p.q):
    ∃ c,Rate p a c u:=by
  have hd:=ready h hq hu hr hm hy ht
  have he:0<share p.q a u p.A:=by rw [share_eq hu];exact chord_pos ha ⟨h.pos,hu⟩
  refine ⟨_,h,hq,hu,hr,ha,hb,div_pos he hd,?_⟩
  unfold diff;rw [div_mul_cancel₀ _ hd.ne',sub_self]
namespace Rate
variable (h:Rate p a c u)
include h
theorem up':StrictMonoOn (diff p a c u) (Ioo 0 u):=by
  intro x hx y hy he
  exact sub_lt_sub (mul_lt_mul_of_pos_left (up h.region h.dn (h.region.pos.trans h.tip) hx.1 hy.1 he) h.price)
    (share_down h.dn h.pos h.lo hx hy he)
theorem top:0<diff p a c u u:=by
  rw [←h.even]
  have hv:=h.region.pos.trans h.tip
  unfold diff
  linarith only [mul_lt_mul_of_pos_left (up h.region h.dn hv h.region.pos hv h.tip) h.price,
    share_top h.dn h.pos h.lo ⟨h.region.pos,h.tip⟩]
end Rate
end Below
end Chambers.Crest