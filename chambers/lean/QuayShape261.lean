import QuayBoth261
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

variable {q A Z b:ℝ}
def Shape (a:Site→Plane) (v:Site) (x t b:ℝ):=∃d:Site,d.1=(0,b) ∧ d.2.1=t*yA (decode v) ∧ Works a v x d
theorem shape (k:Peak v a) (ha:0<(decode v).α) (hx:Critical a v x)
    (hw:∀B:Both v a x,forceGap (decode v) a x B.panel.gap t b):Shape a v x t b:=by
  by_cases hn:circuit (F v)
  · obtain ⟨B⟩:=both k ha hx hn
    obtain ⟨e,j,hi,ho⟩:=hw B
    refine ⟨pack (decode v) t b e j,?_,?_,hi,.inr ⟨_,B.panel,B.splits,ho⟩⟩
    · simp [pack,Rock.Beacon.Y,Sct.Jump.Wire.Fresh.vector,vector]
    simp [pack,Rock.Beacon.Y,Sct.Jump.Wire.Fresh.vector,vector,ChamberNegativeAction.direction]
  let C:Site→L[ℝ]ℝ:=input (decode v) a x
  have hb:0<C B.2:=(Strong.response k ha hx).1
  let j:Site:=((0,b),t*yA (decode v),0,0)
  let s:=(-1-C j)/C B.2
  refine ⟨j+s • B.2,by simp [j,B],by simp [j,B],?_,.inl hn⟩
  change C (j+s • B.2)<0
  rw [map_add,map_smul,smul_eq_mul]
  unfold s;rw [div_mul_cancel₀ _ hb.ne'];linarith

theorem large (hl:-(1/2)<q) (hq:q<0) (hz:0<Z):∀ᶠ A:ℝ in atTop,
    ∀ (v:Site) (a:Site→Plane) (x:ℝ),v.1.1=q→v.2.1=A→(decode v).θ≤Z→
      Peak v a→0<(decode v).α→Critical a v x→Shape a v x 0 (-1):=by
  let M:=2*(1-q)/(-q)*Z
  have hs:0<(1-q)/(-q):=div_pos (by linarith) (neg_pos.mpr hq)
  have hM:0<M:=by unfold M;rw [mul_div_assoc];positivity
  filter_upwards [Rock.Beacon.diminish hl hq hM] with A hA v a x hq' hA' hZ k ha hx
  have h:=k.sound
  let p:=decode v
  have hh:4<A:= (Rock.Beacon.four h.toArea h.dn).trans_eq hA'
  have hu:0<Rock.Beacon.rate p.q A:=Rock.Beacon.rate_pos h.dn (by linarith)
  have hi:p.β≤(A-1)*M:=by
    refine ((le_add_of_nonneg_right ha.le).trans ((Rock.Beacon.scale h.toArea h.dn hA'.le).trans
      (mul_le_mul_of_nonneg_left hZ hu.le))).trans ?_
    rw [Rock.Beacon.rate,show (decode v).q=q from hq',mul_div_assoc]
    unfold M;rw [mul_div_assoc]
    linarith only [mul_nonneg (show 0≤A-3 by linarith) (mul_nonneg hs.le hz.le)]
  apply shape k ha hx
  intro B
  exact hA p hq' hA' (h.toArea.negative_C h.dn) ha h.theta.le (h.theta.trans h.toArea.back)
    hi B.data k.index k.pin hx.1 B.member B.hit (k.convert.mp hx).one B.panel

theorem small (hl:-(1/2)<q) (hq:q<0) (hD:0<A):∃ δ> (0:ℝ),∃ N> (0:ℝ),
    ∀ (v:Site) (a:Site→Plane) (x:ℝ),v.1.1=q→v.2.1≤A→(decode v).θ<δ→
      Peak v a→0<(decode v).α→Critical a v x→Shape a v x 1 (-N*(decode v).θ):=by
  obtain ⟨δ,hδ,N,hN,h⟩:=Rock.Beacon.exactWind hl hq hD
  refine ⟨δ,hδ,N,hN,?_⟩
  intro v a x hq' hA hθ k ha hx
  apply shape k ha hx
  intro B
  have hw:=k.sound
  have ht:ChamberNegativeAction.Range (decode v):=⟨hw.pos,by linarith only [hw.low],hw.dn⟩
  have hi:deriv (rayReturn (decode v).field (a v)) x=1:=(k.convert.mp hx).one
  exact Rock.Beacon.amplify B.data ht k.index hw.theta.le ha (hw.toArea.negative_C hw.dn)
    (hw.theta.trans hw.toArea.back) k.pin hx.1 B.member B.hit hi B.panel
    (h _ hq' hA hw.toArea ha hθ _ le_rfl B.data B.hit hi)
theorem falls (h:Area p) (hq:p.q<0):yA p< -(1/2):=by
  have hh:=Rock.Beacon.four h hq
  have hs:2/(1+p.A)<1/2:=(div_lt_iff₀ (add_pos one_pos h.pos)).mpr (by linarith)
  unfold yA Params.k
  linarith only [hs,hq]
end Chambers.Quay
