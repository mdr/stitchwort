namespace Shop.Weather

-- The first day's weather from Open-Meteo, https://open-meteo.com/en/docs. Its `daily` answer is in columns.
import Std (Date, Duration, Http, Json, List, Option, Result, Text)
import Std.Http (Client, Hole, Origin, Path, Problem)
import Std.Http.Method (Get)
import Std.Http.Client (Answers)

--| Degrees Celsius as Open-Meteo writes them, such as 24.1.
type Degrees = new Json.Number

instance Degrees.json: Json.Codec Degrees :=
  Json.Codec.via (degrees => Json.JNumber degrees.value) (match
    | Json.JNumber number => Ok (Degrees number)
    | _ => Err "expected a number of degrees")

--| Columns: the n-th of `highs` is for the n-th of `time`.
@[json]
type Daily = {
  time: List Date,
  @[json.name "temperature_2m_max"] highs: List (Option Degrees)
}

@[json]
type Forecast = { daily: Daily }

def Daily.high (daily: Daily) (day: Date): Option Text :=
  let highs <- (daily.time.zip daily.highs).lookup day
  highs.map (degrees => "${degrees.value.plain}°C")

type Ask = {
  latitude: Option Text,
  longitude: Option Text,
  daily: Option Text,
  timezone: Option Text,
  first: Option Date,
  last: Option Date
}

def Paths.forecast: Path Ask :=
  Path.of (latitude longitude daily timezone first last => { latitude, longitude, daily, timezone, first, last })
    |> .at "v1"
    |> .at "forecast"
    |> .query .latitude (Hole.text "latitude")
    |> .query .longitude (Hole.text "longitude")
    |> .query .daily (Hole.text "daily")
    |> .query .timezone (Hole.text "timezone")
    |> .query .first (Hole.date "start_date")
    |> .query .last (Hole.date "end_date")
    |> .path

--| The highest temperature of that day at the shop, in Edinburgh.
def forecast (api: Origin) (day: Date): {Client} Result Forecast Problem :=
  Client.call Get api Paths.forecast
    {
      latitude = Some "55.95",
      longitude = Some "-3.19",
      daily = Some "temperature_2m_max",
      timezone = Some "Europe/London",
      first = Some day,
      last = Some day
    }
    Forecast
    (within := Duration.ofMillis 1500)

--| `None` if the service is slow, down, or has no forecast for that day.
def high (api: Origin) (day: Date): {Client} Option Text := match forecast api day with
  | Ok found => found.daily.high day
  | Err _ => None

def api: Origin := Origin.of "http://weather.internal"

--| The shape the documentation gives: `daily` has a `time` array and one array for each variable asked for.
def shown: Text :=
  "{\"latitude\":55.95,\"longitude\":-3.19,\"elevation\":44.8,\"timezone\":\"Europe/London\",\"daily_units\":{\"temperature_2m_max\":\"°C\"},\"daily\":{\"time\":[\"2027-01-04\",\"2027-01-05\"],\"temperature_2m_max\":[6.5,null]}}"

def answering (text: Text): Answers := _ _ => Ok (Http.okText "application/json" text)

test "the day's column, and a day with a null or none at all" :=
  [4, 5, 6].map (day => Client.given (answering shown) (() => high api (Date.of 2027 1 4 |> .addDays (day - 4))))
    == [Some "6.5°C", None, None]

test "what we don't read" :=
  Json.unread Forecast shown == Ok ["latitude", "longitude", "elevation", "timezone", "daily_units"]

--| Its error, as the documentation has it.
test "an error of theirs is no weather" :=
  let refused: Answers := _ _ =>
    Ok
      (Http.Response.ofText Http.Status.badRequest "application/json"
          "{\"error\":true,\"reason\":\"Cannot initialize WeatherVariable from invalid String value tempeture_2m for key hourly\"}")
  Client.given refused (() => high api (Date.of 2027 1 4)) == None
