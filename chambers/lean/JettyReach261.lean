import JettyAllowance261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Jetty.Dock
open FourCycles (Params)
open Sct.Jump (Site F decode)
open Sct.Jump.Fade (axis paint ink tower canvas cap start)
open ChamberWeakWall (Wall)
open Ascend.Basin (code)
open Bautin (model)
variable {f:Coeff} {p:Params} {v:Site} {z:Space} {q C A b:ℝ}
open Sct.Jump.Fade (board region compact budget inside)
open ChamberWeakPath (bound curve)

theorem Label.reaches (h:Label f (ocean q C A)) (hd:Chart ((q,C),A)) (ha:A≤b):
    ∃ y,C≤y ∧ Label f (ocean q y b):=by
  obtain ⟨L,hL,hh⟩:=allowance hd b
  have hC:0<C:=hd.dock.cp
  let R:=region C A b L
  let P(w:Plane):=tower (board q w)
  let S:Set Plane:={w | w∈R ∧ Label f (decode (P w))}
  have hs:S⊆R:=fun _ h=>h.1
  have hc:IsCompact R:=Sct.Jump.Fade.compact hC hL
  have hk (w:Plane) (hw:w∈R):Chart (board q w):=
    ⟨hd.1,hd.2.1,hd.2.2.1.trans_le hw.1,hd.2.2.2.trans_le hw.2.1.1⟩
  have ht:IsClosed S:=by
    apply isClosed_of_closure_subset
    intro w hw
    have hr:=closure_minimal hs hc.isClosed hw
    have hu:ContinuousAt P w:=(hk w hr).smooth.continuousAt.comp (by unfold board;fun_prop)
    exact ⟨hr,Label.limit hu (hk w hr).dock ((mem_closure_iff_frequently.mp hw).mono (fun _ h=>h.2))⟩
  have hp:(C,A)∈S:=⟨⟨le_rfl,⟨le_rfl,ha⟩,by simp [budget]⟩,h⟩
  obtain ⟨w,hw,he⟩:=(hc.of_isClosed_subset ht hs).exists_isMaxOn ⟨_,hp⟩ continuous_snd.continuousOn
  rcases hw.1.2.1.2.eq_or_lt with hi|hi
  · rw [←hi];exact ⟨w.1,hw.1.1,hw.2⟩
  obtain ⟨X,hX,hY,hf⟩:=(hk _ hw.1).dock.rise hw.2
  have hg:=hY.trans (hh _ hw.1.2.1 _ hw.1.1)
  obtain ⟨t,ht,_,hf,_⟩:=((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (b-w.2) from Ioo_mem_nhdsGT (sub_pos.mpr hi)).and hf).exists
  change Label f (curve (ocean q w.1 w.2) X t) at hf
  rw [drift] at hf
  have hs':(w.1+X*t,w.2+t)∈S:=⟨inside hC hw.1 ht.1.le (by linarith only [ht.2]) hX hg,hf⟩
  exact ((add_lt_add_left ht.1 w.2).not_ge (by simpa using he hs')).elim
theorem unlimited (hp:Ascend.LeastSide p) {m:Plane} (ht:p.field.trace m<0) (he:Corners.Loaded 2 (model p) m)
    (ha:p.A≤b):∃ y,p.C≤y ∧ Chart ((p.q,y),b) ∧ Label (model p) (ocean p.q y b):=by
  obtain ⟨u⟩:=pair he ht
  obtain ⟨w⟩:=arrival hp u
  have hq:w.chart.q<0:=w.equal.1.symm ▸ hp.right
  have hm:=w.dock hq
  have hh:=reached w hq (congrArg Prod.fst he.full)
  have hu:Chart ((w.chart.q,w.chart.C),w.chart.A):=hm.chart
  have hv:=w.bound p m rfl rfl hp (JoinedIn.refl he.live) u
  have hw:Label (model p) (ocean w.chart.q w.chart.C w.chart.A):=hm.out.symm ▸ hh
  rw [w.equal.1,w.equal.2] at hu hw
  obtain ⟨y,hy,he⟩:=hw.reaches hu (hv.trans ha)
  exact ⟨y,hy,⟨hu.1,hu.2.1,hu.2.2.1.trans_le hy,hu.2.2.2.trans_le (hv.trans ha)⟩,he⟩
end Chambers.Jetty.Dock