import QuaySlab261

/-! If no weak limit were accessible, the central height
    would grow without bound at fixed force. At large height
    the force can be made arbitrarily small. The minimum of
    the height in an exponentially tapered strip then contradicts
    a simultaneous decreasing motion. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Quay
open FourCycles Confinement One.Stable
open Ascend Ascend.Basin
open Bautin (model)
open Ascend.Basin.Vale (Pin echo)
variable {p:Params} {m:Plane} {x y s t l r L I J:ℝ} {a:Patch→Plane} {u v d:Patch} {f:Coeff}
open Sct.Jump (Site Node F decode D dr dr_eq Hit returns window)
open Sct.Jump.Shoal.Keel (Shelf Visits)
open Sct.Jump (B Knot)
open Sct.Jump.Wire.Flex (Panel)
variable {c:Knot v} {z:ℝ}
open Sct.Jump.Reed (lane begin analytic derivative)
open Sct.Jump (scalar)
open Sct.Jump.Reed (edge alpha value)
open FourCycles.Restoration Ascend.Motion
open ChamberSourceVariation (ray)
open Sct.Jump (g g₀ g_smooth view_eq ratio_eq cols)
open Sct.Jump (Guide Rising tune tune_zero)
open Sct.Jump.Shoal.Keel (line line_move linear speed rising descend)
open Rock.Beacon (pack input forceGap)
open ChamberResponse (yA)
open Sct.Jump.Wire (vector)
open Sct.Jump.Fade (score)
variable {q C A Z:ℝ}

theorem impossible (hf:Blocked f) (hl:-(1/2)<q) (hq:q<0) (h:Draw f q (A,Z)):False:=by
  obtain ⟨H,hH⟩:=eventually_atTop.1 (large hl hq h.bound.2)
  obtain ⟨D,hD,hd⟩:=unlimited hf hl hq h H
  have h₀:0<D:=(by norm_num: (0:ℝ)<4).trans hd.bound.1
  obtain ⟨δ,hδ,N,hN,hg⟩:=small hl hq h₀
  obtain ⟨s,hs,hh⟩:=diminish hf hl hq hd (hH _ hD.le) hδ
  have hZ:0<s:=hh.bound.2
  let S:=slab D s N
  have hc:IsCompact {b∈S|Draw f q b}:=hf.compact (A:=D) (Z:=s) hl hq slab_closed (fun _ hw=>⟨hw.1,height hZ hw,hw.2.1⟩)
  obtain ⟨b,⟨hb,v,hw,hq',he⟩,hmin⟩:=hc.exists_isMinOn ⟨(D,s),start,hh⟩ continuous_fst.continuousOn
  obtain ⟨a,x,k,hx⟩:=hw.inner
  have hv:(decode v).θ=b.2:=(theta _ hq').symm.trans (congrArg Prod.snd he)
  have hv':v.2.1=b.1:=congrArg Prod.fst he
  obtain ⟨d,h₁,h₂,hd⟩:=hg v a x hq' (hv'.trans_le hb.1) ((hv.trans_le hb.2.1).trans_lt hs) k hw.active hx.1
  have hy:=falls hw.fit.area hw.fit.dn
  obtain ⟨t,hr,ht,ht'⟩:=((push hf hw hq' he k hx hd (congrArg Prod.fst h₁)).and
    ((stays hb hN hZ hy).and eventually_mem_nhdsWithin)).exists
  simp only [h₁,h₂,one_mul,hv] at hr
  have hh:b.1≤b.1+t*yA (decode v):=hmin (show (b.1+t*yA (decode v),b.2+t*(-N*b.2))∈{b∈S|Draw f q b} from ⟨ht,hr⟩)
  linarith only [hh,mul_neg_of_pos_of_neg (show 0<t from ht') (show yA (decode v)<0 by linarith only [hy])]

theorem arrival (ho:(field f).cycles.encard=1) (hv:Initial v) (hs:Sct.Jump.Close f v):∃w,Harbor f w:=by
  by_contra! hn
  have hf:Blocked f:=⟨ho,hn⟩
  obtain ⟨w,hw⟩:=(settle hs hv).exists
  obtain ⟨u,_,_,hu⟩:=hf.turn hw
  exact impossible hf hu.fit.low hu.fit.dn (show Draw f u.1.1 (imageAt u.1.1 u) from ⟨u,hu,rfl,rfl⟩)

theorem from_neutral (ho:(field f).cycles.encard=1) (hp:LeastSide p) (hy:0<m.2)
    (ht:p.field.trace m<0) (hr:Corners.Room (model p) m) (hn:neutral (model p))
    (hs:Sct.Jump.Close f (code p)):∃w,Harbor f w:=by
  obtain ⟨x,hx⟩:=find hr hy hn
  have hh:=hx.least hp ht
  have hv:=fit_of_least hh (hx.G hp ht)
  apply arrival ho (v:=code p) _ hs
  exact ⟨⟨hv,m,⟨hv.area,hp.right,hx.zero,good_det hx.good,hy⟩,ht.le⟩,hh.shift⟩
end Chambers.Quay
