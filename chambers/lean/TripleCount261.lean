import AxisUnion261
import RootsPath261
import VacantCover261
import ChartLower261

/-! Three vacant components for each mixed triple of marks
with three directions at infinity. -/
open Set
noncomputable section
namespace Chambers.AlignTrio
open FourRoots.Row

theorem cover : VacantCover (3,1,2,1) 3 := by
  refine ⟨![(AxisThree.B 1).chosen,(sample 1).chosen,(sample (-1)).chosen],?_⟩
  intro f ho hr
  rcases split f.property ho hr with he|⟨g,hj,he⟩
  · exact ⟨0,AxisThree.joined f.property ho hr he⟩
  rcases he.joined hj.target_mem (Duet.Hyper.vacancy hj ho) with ht|ht
  · exact ⟨1,hj.trans ht⟩
  exact ⟨2,hj.trans ht⟩

theorem two_sources : (vacantRow (3,1,2,1)).encard = 3 := by
  apply cover.count
  intro i; fin_cases i
  · exact Chart.entries_all 23
  · exact Chart.entries_all 24
  exact Chart.entries_all 25

theorem two_sinks : (vacantRow (3,1,1,2)).encard = 3 := by
  apply cover.reverse.count
  intro i; fin_cases i
  · exact Chart.entries_all 20
  · exact Chart.entries_all 21
  exact Chart.entries_all 22

end Chambers.AlignTrio