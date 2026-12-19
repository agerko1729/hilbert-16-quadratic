import QuaySide261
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

variable {ι:Type*} {l:Ultrafilter ι} {b:ι→Site} {r:ι→ℝ}
theorem border (k:Peak v a) (hb:Tendsto b l (𝓝 v)) (hs:∀ᶠ i in (l:Filter ι),Peak (b i) a ∧ Critical a (b i) (r i)):
    ∃x,Tendsto r l (𝓝 x) ∧ ((x=0 ∧ (decode v).α=0) ∨ Critical a v x):=by
  obtain ⟨x,hx,h⟩:=k.down_limit hb (hs.mono fun _ h=>⟨h.2.1,(h.1.convert.mp h.2).flat.le⟩)
  refine ⟨x,hx,h.imp_right (fun h=>⟨h,?_⟩)⟩
  exact tendsto_nhds_unique ((k.at_slope h).continuousAt.tendsto.comp (hx.prodMk_nhds hb))
    (tendsto_const_nhds.congr' (hs.mono fun _ h=>h.2.2.symm))
theorem narrows (k:Peak v a) (ha:0<(decode v).α) (h:Critical a v x) {S:Set ℝ} (hs:S∈𝓝 x):
    ∀ᶠ w in 𝓝 v,Peak w a → ∀y,Critical a w y→y∈S:=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro p hp
  by_contra! hn
  have hh:∀ᶠ w in (p:Filter Site),∃y,Peak w a ∧ Critical a w y ∧ y∉S:=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with w hh
    push Not at hh
    obtain ⟨hk,y,hy,hn⟩:=hh
    exact ⟨y,hk,hy,hn⟩
  obtain ⟨r,hr⟩:=hh.choice
  obtain ⟨y,hy,he⟩:=border (r:=r) k (tendsto_id.mono_left hp) (hr.mono fun _ h=>⟨h.1,h.2.1⟩)
  have he:=he.resolve_left (fun h=>ha.ne' h.2)
  rw [←Strong.unique k ha h he] at hy
  obtain ⟨w,hw,hh⟩:=(hr.and (hy.eventually hs)).exists
  exact hw.2.2 hh

theorem corridor (k:Peak v a) (ha:0<(decode v).α) (hc:¬circuit (F v)):∀ᶠ w in 𝓝 v,¬circuit (F w):=
  k.works.eventually (Limit.no_circuit_near (k.room.nobad ((Ascend.trace ..).symm.trans_ne (k.tr_neg ha).ne)) k.room.inf hc)
theorem fresh (k:Peak v a) (ha:0<(decode v).α) (h:Critical a v x):Initial v:=by
  have hi:LeastSide (decode v):=⟨k.sound.pos,k.index.low,k.sound.dn,k.index.theta⟩
  have hu:=k.convert.mp h
  have ht:=k.tr_neg ha
  exact ⟨⟨fit_of_least (hu.least hi ht) (hu.G hi ht),a v,k.sound,k.trace⟩,ha⟩

def Clears (v d:Site):=¬circuit (F v) ∨ ∃ c:Knot v,∃ p:Panel v c,
    0<fderiv ℝ p.gap v B.2 ∧ 0<fderiv ℝ p.gap v d
theorem Clears.safe (hc:Clears v d) (k:Peak v a) (hf:(field f).cycles.encard=1) (hv:Initial v):
    ∀ᶠ z:Site×ℝ in 𝓝 (v,0),Side f v z.1 → 0<z.2 → ¬circuit (F (line d z)):=by
  have ht:=(line_move v d).start
  rcases hc with hi|⟨c,p,hp,hd⟩
  · exact (ht.eventually (corridor k hv.active hi)).mono fun _ h _ _=>h
  filter_upwards [rising p.analytic hd,ht.eventually p.rails,continuousAt_fst.eventually k.place,
    continuousAt_fst.eventually (toward k hv.fit.sun p hp),ht.eventually hv.near] with z hh hr hm hs hu hl ht hn
  have he:0≤p.gap z.1:=by
    rcases hl with he|hl
    · rw [he,p.zero]
    obtain ⟨r,hr'⟩:=(hm hl.1.toShore).linked ((hm hl.1.toShore).tr_neg hl.1.active) hl.2 hf
    exact (hs (Sct.Jump.Wire.Flex.edge hl.1.fit.area hl.1.fit.dn) _ hr').le
  obtain ⟨m,hk,hj⟩:=hu.here
  exact (he.trans_lt (hh ht)).ne' (Jetty.detects p hr hk hj hu.fit.sun hn)
end Chambers.Quay
